module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Points
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Shift
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale
import TauCeti.AlgebraicGeometry.AdicSpace.Cont.DominatingUnit
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Local sections of étale schemes on the analytic étale site

Paper: Sch1 Theorem 9.3 (comparison of étale sites), used in Complete
Theorem I.3.5.3.2, p. 103. An étale scheme over the spectrum of a strongly
noetherian Tate ring acquires a section, near each adic point whose support
lies in its image, after an étale map of adic spaces. More precisely, a section
over any affinoid factors, near each point, through a section over an étale
affinoid. The pseudouniformizer is a natural number p.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing

open CategoryTheory CategoryTheory.Limits TauCeti Huber ValuationSpectrum Polynomial Filter
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open PreAdicSpace
open scoped AlgebraicGeometry

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

section Algebra

variable {B D : Test}

private theorem invertAt (x : B.space.obj) (s : B.R)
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

/-- The support of an adic point, as a point of the spectrum. -/
@[expose] def supportPoint (B : Test) (x : B.space.obj) : Spec (CommRingCat.of B.R) :=
  (⟨(B.valuations x).val.supp, inferInstance⟩ : PrimeSpectrum B.R)

/-- Supports are compatible with morphisms of affinoids. -/
theorem supportPoint_map (a : B.space ⟶ D.space) (x : B.space.obj) :
    sp ρ(a) (supportPoint B x) = supportPoint D (a.hom.base x) := by
  apply PrimeSpectrum.ext
  change (B.valuations x).val.supp.comap ρ(a) = (D.valuations (a.hom.base x)).val.supp
  rw [Test.valuations_apply, Pair.Hom.spaComap_val, supp_comap]

/-- Shrink an affinoid near a point so that its spectrum maps into a given open
subset containing the support of the point. -/
theorem shrink_into (x : B.space.obj) (O : (Spec (CommRingCat.of B.R)).Opens)
    (hx : supportPoint B x ∈ O) :
    ∃ (C : Test) (u : C.space ⟶ B.space), IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ ∀ z, sp ρ(u) z ∈ O := by
  obtain ⟨_, ⟨s, rfl⟩, hs, hO⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx O.isOpen
  obtain ⟨C, u, hu, hy, hr⟩ := invertAt x s hs
  exact ⟨C, u, hu, hy, fun z ↦ hO fun h ↦ z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h hr)⟩

private theorem solution {R S E : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing E]
    (T : StandardEtalePresentation R S) (a : R →+* E) (y : E)
    (hy : (T.f.map a).eval y = 0) (hg : IsUnit ((T.g.map a).eval y)) :
    ∃ l : S →+* E, l.comp (algebraMap R S) = a ∧ l T.x = y := by
  let := a.toAlgebra
  rw [eval_map] at hy hg
  have h : T.P.HasMap y := ⟨hy, hg⟩
  let l := (T.lift y h).comp T.equivRing.toAlgHom
  refine ⟨l.toRingHom, RingHom.ext l.commutes, ?_⟩
  change l T.x = y
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, T.equivRing_x, StandardEtalePair.lift_X]

private theorem standard_ext {R S E : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing E]
    (T : StandardEtalePresentation R S) {a b : S →+* E}
    (h : a.comp (algebraMap R S) = b.comp (algebraMap R S)) (hx : a T.x = b T.x) : a = b := by
  let := (b.comp (algebraMap R S)).toAlgebra
  let l : S →ₐ[R] E := { __ := a, commutes' := RingHom.congr_fun h }
  let m : S →ₐ[R] E := { __ := b, commutes' := fun _ => rfl }
  exact congrArg AlgHom.toRingHom (show l = m from T.hom_ext hx)

private theorem near_chart {L : Test} (a : B.space ⟶ D.space)
    (v : L.space ⟶ D.space) [IsOpenImmersion v.hom] {y : B.space.obj}
    (hy : a.hom.base y ∈ Set.range v.hom.base) :
    ∃ (A : Test) (b : A.space ⟶ B.space) (c : A.space ⟶ L.space),
      IsOpenImmersion b.hom ∧ y ∈ Set.range b.hom.base ∧ b ≫ a = c ≫ v := by
  obtain ⟨A, b, c, hb, h, he⟩ := Local.refineAt B.space.property a.hom v.hom hy
  exact ⟨A, ObjectProperty.homMk b, ObjectProperty.homMk c, hb, h, ObjectProperty.hom_ext _ he⟩

/-- A simple root over any test comes, near each point, from a root over an étale test. -/
private theorem root_etale [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
    (hp : IsPseudoUniformizer (p : D.R)) (F G : D.R[X]) (hF : F.Monic)
    (a : B.space ⟶ D.space) (c : B.space.obj) (y : B.R)
    (hy : (F.map ρ(a)).eval y = 0) (hg : IsUnit ((G.map ρ(a)).eval y))
    (hd : IsUnit ((F.map ρ(a)).derivative.eval y)) :
    ∃ (V A : Test) (v : V.space ⟶ D.space) (b : A.space ⟶ B.space) (i : A.space ⟶ V.space)
      (z : V.R), AdicSpace.IsEtaleLocalDescription v ∧ IsOpenImmersion b.hom ∧
        c ∈ Set.range b.hom.base ∧ i ≫ v = b ≫ a ∧
        (F.map ρ(v)).eval z = 0 ∧ IsUnit ((G.map ρ(v)).eval z) ∧ ρ(i) z = ρ(b) y := by
  have hp' := pseudo_pull hp a
  obtain ⟨k, hs⟩ := simpleDisc_exists (B := B) (F := F.map ρ(a)) (x := y) hp' hy hd
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.perturb hp')
  obtain ⟨L, hl, hl', l, m, ho, hc, hm, hmon, hsep⟩ := separable_near hp a c F hF y hd N
  obtain ⟨A, b, e, hb, ⟨t, rfl⟩, h⟩ := near_chart a l hc
  let H := F - C ((p : D.R) ^ m)
  obtain ⟨W⟩ := rootChart_exists L (H.map ρ(l)) hmon hsep
  let r := (p : D.R) ^ k
  have hs' : SimpleDisc B p (F.map ρ(a)) y (ρ(a) r) := by
    rw [map_pow, map_natCast]; exact hs
  have ht' : SimpleDisc B p (H.map ρ(a)) y (ρ(a) r) := by
    rw [show H = _ from rfl, Polynomial.map_sub, map_C, map_pow ρ(a), map_natCast ρ(a),
      map_pow ρ(a), map_natCast ρ(a)]
    exact hN m hm
  have hs₁ := hs'.map b
  have ht₁ := ht'.map b
  dsimp only at hs₁ ht₁
  rw [map_pull_comp, ← pull_comp_apply] at hs₁ ht₁
  obtain ⟨z, ⟨hz, hn⟩, _⟩ := ht₁.solve (pseudo_pull hp (b ≫ a))
  obtain ⟨g, ⟨hgW, hgz⟩, _⟩ := W.lift e z (by rw [map_pull_comp, ← h]; exact hz)
  let q := W.π ≫ l
  have hq : g ≫ q = b ≫ a := by rw [← Category.assoc, hgW, h]
  obtain ⟨V, j, i, w, hj, hij, hw, hw', _, hi⟩ :=
    root_along (pseudo_pull hp q) g (F.map ρ(q)) (G.map ρ(q)) W.z (ρ(q) r) (ρ(b) y)
      (by rw [map_pull_comp, hq, ← map_pull_comp, eval_map_apply, hy, map_zero])
      (by rw [map_pull_comp, hq, ← map_pull_comp, eval_map_apply]; exact hg.map _)
      (by rw [map_pull_comp, hq, ← pull_comp_apply, hq]; exact hs₁)
      (by rw [← pull_comp_apply, hq, hgz]; exact hn)
  rw [map_pull_comp] at hw hw'
  refine ⟨V, A, j ≫ q, b, i, w, ?_, hb, ⟨t, rfl⟩, by rw [← Category.assoc, hij, hq], hw, hw', hi⟩
  have hD : D.space.IsAnalytic := .ofPair D.pair D.sheaf
  exact ((AdicSpace.IsEtaleLocalDescription.of_isFiniteEtale W.finite).comp_isOpenImmersion
    l hD).isOpenImmersion_comp j

private theorem algebra_etale [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
    (hp : IsPseudoUniformizer (p : D.R)) {S : Type} [CommRing S] [Algebra D.R S]
    [Algebra.Etale D.R S] (a : B.space ⟶ D.space) (c : B.space.obj) (l : S →+* B.R)
    (hl : l.comp (algebraMap D.R S) = ρ(a)) :
    ∃ (V A : Test) (v : V.space ⟶ D.space) (b : A.space ⟶ B.space) (i : A.space ⟶ V.space)
      (m : S →+* V.R), AdicSpace.IsEtaleLocalDescription v ∧ IsOpenImmersion b.hom ∧
        c ∈ Set.range b.hom.base ∧ i ≫ v = b ≫ a ∧ m.comp (algebraMap D.R S) = ρ(v) ∧
        ρ(i).comp m = ρ(b).comp l := by
  let q := (B.valuations c).val.supp.comap l
  obtain ⟨b, hb, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := D.R) q
  obtain ⟨T⟩ := hstd.nonempty_standardEtalePresentation
  obtain ⟨A, u, _, ⟨t, rfl⟩, hu⟩ := invertAt c (l b) hb
  let n : Localization.Away b →+* A.R := Localization.awayLift (ρ(u).comp l) b hu
  have hn : n.comp (algebraMap S (Localization.Away b)) = ρ(u).comp l :=
    IsLocalization.Away.lift_comp b hu
  have hn' : n.comp (algebraMap D.R (Localization.Away b)) = ρ(u ≫ a) := by
    rw [IsScalarTower.algebraMap_eq D.R S (Localization.Away b), ← RingHom.comp_assoc, hn,
      RingHom.comp_assoc, hl, Test.pull_comp, Pair.Hom.toRingHom_comp]
  have ev (P : D.R[X]) : (P.map ρ(u ≫ a)).eval (n T.x) = n (P.eval₂ (algebraMap _ _) T.x) := by
    rw [← hn', ← Polynomial.map_map, eval_map_apply, eval_map]
  obtain ⟨V, E, v, e, i, z, hv, he, ⟨w, hw⟩, hi, hz, hg, hiz⟩ :=
    root_etale hp T.f T.g T.monic_f (u ≫ a) t (n T.x)
      (by rw [ev]; exact (congrArg n T.hasMap.1).trans (map_zero _))
      (by rw [ev]; exact T.hasMap.2.map _)
      (by rw [derivative_map, ev]; exact T.hasMap.isUnit_derivative_f.map _)
  obtain ⟨m, hm, hmx⟩ := solution T _ z hz hg
  have hc : ρ(i).comp m = ρ(e).comp n := by
    refine standard_ext T ?_ ((congrArg ρ(i) hmx).trans hiz)
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hm, hn', ← Pair.Hom.toRingHom_comp,
      ← Pair.Hom.toRingHom_comp, ← Test.pull_comp, ← Test.pull_comp, hi]
  refine ⟨V, E, v, e ≫ u, i, m.comp (algebraMap S _), hv, inferInstance, ⟨w, ?_⟩, ?_, ?_, ?_⟩
  · change u.hom.base (e.hom.base w) = _
    rw [hw]
  · rw [hi, Category.assoc]
  · rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hm]
  · rw [← RingHom.comp_assoc, hc, RingHom.comp_assoc, hn, ← RingHom.comp_assoc,
      ← Pair.Hom.toRingHom_comp, ← Test.pull_comp]

end Algebra

variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R]

private theorem sp_pull {B C E : Test} (a : B.space ⟶ C.space) (b : C.space ⟶ E.space) :
    sp ρ(a ≫ b) = sp ρ(a) ≫ sp ρ(b) := by
  rw [Test.pull_comp, Pair.Hom.toRingHom_comp, sp_comp]

/-- Paper: Sch1 Theorem 9.3 (comparison of étale sites); Complete
Theorem I.3.5.3.2, p. 103. Let D be a strongly noetherian affinoid in which p is a
pseudouniformizer, and Y an étale scheme over Spec D. Let l be a section of Y over
an affinoid B → D. Near each point of B, the section l is the pullback of a section
m over an étale affinoid V → D. -/
theorem section_factors {p : ℕ} (hp : IsPseudoUniformizer (p : D.R)) {B : Test}
    (a : B.space ⟶ D.space) (c : B.space.obj) {Y : Scheme.{0}}
    (f : Y ⟶ Spec (CommRingCat.of D.R)) (hf : Etale f) (l : Spec (CommRingCat.of B.R) ⟶ Y)
    (hl : l ≫ f = sp ρ(a)) :
    ∃ (V A : Test) (v : V.space ⟶ D.space) (b : A.space ⟶ B.space) (i : A.space ⟶ V.space)
      (m : Spec (CommRingCat.of V.R) ⟶ Y), AdicSpace.IsEtaleLocalDescription v ∧
        IsOpenImmersion b.hom ∧ c ∈ Set.range b.hom.base ∧ i ≫ v = b ≫ a ∧ m ≫ f = sp ρ(v) ∧
        sp ρ(i) ≫ m = sp ρ(b) ≫ l := by
  obtain ⟨q, hq⟩ := Y.affineOpenCover.covers (l (supportPoint B c))
  let j := Y.affineOpenCover.f (Y.affineOpenCover.idx (l (supportPoint B c)))
  obtain ⟨C, u, hu, ⟨t, rfl⟩, hr⟩ := shrink_into c (l ⁻¹ᵁ j.opensRange) ⟨q, hq⟩
  let k := AlgebraicGeometry.IsOpenImmersion.lift j (sp ρ(u) ≫ l) (by
    rintro _ ⟨z, rfl⟩
    exact hr z)
  have hk : k ≫ j = sp ρ(u) ≫ l := AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  obtain ⟨r, hr⟩ := AlgebraicGeometry.Spec.map_surjective (j ≫ f)
  obtain ⟨n, hn⟩ := AlgebraicGeometry.Spec.map_surjective k
  let := r.hom.toAlgebra
  have : Algebra.Etale D.R (Y.affineOpenCover.X (Y.affineOpenCover.idx (l (supportPoint B _)))) :=
    RingHom.etale_algebraMap.mp ((AlgebraicGeometry.HasRingHomProperty.Spec_iff
      (P := @Etale.{0})).mp (by rw [hr]; infer_instance))
  have hl' : n.hom.comp (algebraMap D.R _) = ρ(u ≫ a) := by
    apply sp_inj
    rw [sp_comp, sp_pull, ← hl]
    refine (congrArg₂ (· ≫ ·) hn hr).trans ?_
    rw [← Category.assoc, hk, Category.assoc]
  obtain ⟨V, A, v, b, i, m, hv, hb, ⟨w, hw⟩, hi, hm, him⟩ := algebra_etale hp (u ≫ a) t n.hom hl'
  refine ⟨V, A, v, b ≫ u, i, sp m ≫ j, hv, inferInstance, ⟨w, ?_⟩, ?_, ?_, ?_⟩
  · change u.hom.base (b.hom.base w) = _
    rw [hw]
  · rw [hi, Category.assoc]
  · rw [Category.assoc, ← hr, ← hm, sp_comp]
    rfl
  · rw [sp_pull, Category.assoc, ← hk, ← Category.assoc, ← sp_comp, him, sp_comp, Category.assoc,
      ← hn]
    rfl

end Masullo.Complete.BettiLattices.FormalGluing
