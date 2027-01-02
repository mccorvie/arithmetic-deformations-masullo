module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicChoice
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicProduct
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicNewton
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicRefine
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicBoundsRational
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# Pulling étale covering sieves back to the adic basis

Complete, Theorem II.3.8.4.1, p. 211. Given a point, shrink the first
rational chart so that a scaled algebraic approximation can be adjoined
by a finite étale map. Reimpose the last rational chart and solve the
original equation there after further rational refinement. Both rational
composites are over their original sources in the basis presentation.

The point criterion works for arbitrary valuation rank. No finiteness
of the sieve or nonemptiness of the space is needed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory Opposite AlgebraicGeometry Polynomial

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {X : PadicFormalTarget P}

section Refinement

variable {S V B T D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
  {W : Type u} [CommRing W] [IsDomain W] [ValuationRing W]
  [TauCeti.IsAbsolutelyIntegrallyClosed W]

private theorem realize_root {a : S ⟶ V} {b : V ⟶ B}
    (ha : RationalChart (P := P) a) (hb : FiniteEtaleChart (P := P) b)
    (hw : PlusRing p W) (x : B →+* W) (u : W) {d s : V} {H A L : V[X]}
    (hd : x (b.hom d) ≠ 0) (hs : x (b.hom s) ≠ 0)
    (hm : H.Monic) (he : A * H + L * H.derivative = Polynomial.C s)
    (hr : H.eval₂ (x.comp b.hom.toRingHom) (x (b.hom d) * u) = 0) :
    ∃ (R D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (i : V ⟶ R) (f : R ⟶ D) (j : B ⟶ D) (z : D →+* W) (h r : D) (m : ℕ),
      RationalChart (P := P) (a ≫ i) ∧ FiniteEtaleChart (P := P) f ∧ b ≫ j = i ≫ f ∧
      z.comp j.hom.toRingHom = x ∧ h ∣ (p : D) ^ m ∧ z h ≠ 0 ∧ z r = z h * u := by
  have : IsAdicComplete (Ideal.span {(p : W)}) W := hw.1
  have hp : (p : W) ≠ 0 := fun h ↦ zero_ne_one (hw.2.1.left (by simp only [h, zero_mul]))
  let w := x.comp b.hom.toRingHom
  have hds : w (d * s) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hd hs
  obtain ⟨m, hdiv⟩ := TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff
    (ϖ := (p : W)) hds
  obtain ⟨R, i, hi⟩ := exists_bound (P := P) (d * s) m
  obtain ⟨y, hy⟩ := hi.lift hw w hdiv
  have h := hi.2.1
  rw [map_mul] at h
  have hu : IsUnit (algebraMap R (Localization.Away (p : R)) (i.hom s)) :=
    (IsLocalization.Away.algebraMap_isUnit_iff _).mpr ⟨m, (dvd_mul_left _ _).trans h⟩
  obtain ⟨D, f, j, z, r, hf, hj, hz, hzf, hrz⟩ := finiteEtale_product hb i hi.1 y x
    hy.symm hp hm he hu (w d * u) (by rw [hy]; exact hr)
  have hfd := map_dvd f.hom (show i.hom d ∣ (p : R) ^ m from (dvd_mul_right _ _).trans h)
  rw [map_pow, map_natCast] at hfd
  have hzd : z (f.hom (i.hom d)) = w d :=
    (RingHom.congr_fun hzf (i.hom d)).trans (RingHom.congr_fun hy d)
  exact ⟨R, D, i, f, j, z, f.hom (i.hom d), r, m, rational_comp_arbitrary_bound ha hi,
    hf, hj, hz, hfd, hzd ▸ hd, by rw [hzd, hrz]⟩

private theorem solve_equation {c : B ⟶ T} (hc : RationalChart (P := P) c)
    (j : B ⟶ D) (hw : PlusRing p W) (x : T →+* W) (z : D →+* W)
    (hz : z.comp j.hom.toRingHom = x.comp c.hom.toRingHom)
    {h r : D} {m k : ℕ} {u : W} (hh : h ∣ (p : D) ^ m) (hn : z h ≠ 0) (hr : z r = z h * u)
    {F G : T[X]} (hd : F.derivative.eval₂ x u ∣ (p : W) ^ k) (hg : G.eval₂ x u ∣ (p : W) ^ k)
    (hf : (p : W) ^ (2 * k + 1) ∣ F.eval₂ x u) :
    ∃ (Z : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (g : D ⟶ Z) (q : T ⟶ Z) (w : Z →+* W) (t : Z),
      RationalChart (P := P) g ∧ c ≫ q = j ≫ g ∧ w.comp q.hom.toRingHom = x ∧
      F.eval₂ q.hom.toRingHom t = 0 ∧ G.eval₂ q.hom.toRingHom t ∣ (p : Z) ^ k := by
  obtain ⟨E, e, l, y, he, hl, hye, hyl⟩ := rational_reimpose hc j hw x z hz
  have hy (d : D) : y (e.hom d) = z d := RingHom.congr_fun hye d
  have heh := map_dvd e.hom hh
  rw [map_pow, map_natCast] at heh
  obtain ⟨Z, v, w, t, hv, hwv, ht, hu⟩ := newton_chart he hw y l x hyl heh
    (by rw [hy]; exact hn) (r := e.hom r) (u := u) (by rw [hy, hy, hr]) hd hg hf
  refine ⟨Z, e ≫ v, l ≫ v, w, t, hv, ?_, ?_, ht, hu⟩
  · rw [← Category.assoc, hl, Category.assoc]
  · exact (congrArg (fun f : E →+* W ↦ f.comp l.hom.toRingHom) hwv).trans hyl

private theorem refine_sieve {a : S ⟶ V} {b : V ⟶ B} {c : B ⟶ T}
    (ha : RationalChart (P := P) a) (hb : FiniteEtaleChart (P := P) b)
    (hc : RationalChart (P := P) c) (U : Sieve (Spec (CommRingCat.of (Localization.Away (p : T)))))
    (hs : U ∈ Scheme.etaleTopology _) (hw : PlusRing p W) (hn : ¬IsUnit (p : W))
    (x : T →+* W) :
    ∃ (R D Z : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (i : V ⟶ R) (f : R ⟶ D) (g : D ⟶ Z) (q : T ⟶ Z) (w : Z →+* W),
      RationalChart (P := P) (a ≫ i) ∧ FiniteEtaleChart (P := P) f ∧
      RationalChart (P := P) g ∧ (a ≫ b ≫ c) ≫ q = (a ≫ i) ≫ f ≫ g ∧
      U (onSpec q) ∧ w.comp q.hom.toRingHom = x := by
  obtain ⟨F, G, u, k, d, s, H, A, L, h₁, h₂, h₃, hd, hws, hm, he, hr, hU⟩ :=
    etale_choice hb hc U hs hw hn x
  obtain ⟨R, D, i, f, j, z, h, r, m, hi, hf, hj, hz, hh, hzh, hzr⟩ :=
    realize_root ha hb hw (x.comp c.hom.toRingHom) u (d := d) hd hws hm he hr
  obtain ⟨Z, g, q, w, t, hg, hq, hwt, ht, hu⟩ :=
    solve_equation hc j hw x z hz hh hzh hzr h₁ h₂ h₃
  refine ⟨R, D, Z, i, f, g, q, w, hi, hf, hg, ?_, hU q.hom.toRingHom t ht hu, hwt⟩
  rw [Category.assoc, Category.assoc, hq, ← Category.assoc b, hj,
    Category.assoc, Category.assoc]

end Refinement

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The pullback of any big
étale covering sieve on the punctured spectrum covers in the original
all-rank adic topology. -/
theorem etale_pullback_cover (U : AdicEt (eta X)) (S : Sieve ((generic X).obj U))
    (hs : S ∈ Scheme.etaleTopology _) :
    S.functorPullback (generic X) ∈ JAdic (eta X) U := by
  apply cover_of_points U S
  intro W _ _ _ _ hw hn x
  obtain ⟨A, V, B, j, hA, hj, a, b, c, ha, hb, hc, he⟩ := (ULift.down U.unop).property
  obtain ⟨R, D, Z, i, f, g, q, w, hi, hf, hg, hq, hS, hwq⟩ :=
    refine_sieve ha hb hc S hs hw hn x
  refine ⟨Z, q, ⟨A, R, D, j, hA, hj, a ≫ i, f, g, hi, hf, hg, ?_⟩, hS, w, hwq⟩
  change _ = (models P).map q.op ≫ (ULift.down U.unop).obj.val
  rw [← he, ← Category.assoc, ← Functor.map_comp, ← op_comp, hq]

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The generic spectrum functor
on analytic charts is cocontinuous for the big étale topology. -/
theorem generic_isCocontinuous (X : PadicFormalTarget P) :
    (generic X).IsCocontinuous (JAdic (eta X)) Scheme.etaleTopology where
  cover_lift {U S} hs := etale_pullback_cover U S hs

section Comparison

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable (X : PadicFormalTarget P)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The analytic pullback of
the arc unit on the model constants is invertible at every positive precision. -/
theorem constants_isIso_all (r : ℕ+) :
    IsIso ((analyticPull X).mapDerivedCategory.map ((arcUnit X).app
      ((singleFunctor _ 0).obj ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p ^ r.val))))))) :=
  constants_isIso X (generic_isCocontinuous X) r

/-- The comparison on the analytic site now requires only the arc
sheafification of the section of the fixed points. -/
theorem analyticUnit_isIso_of_arc_fixedUnit (r : ℕ+)
    (hf : IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (fixedUnit P X r))) : IsIso (analyticUnit P X r) :=
  analyticUnit_isIso_of P X r (constants_isIso_all X r) hf

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Apply the comparison for
the actual nearby cycles map with the étale cover lifting input discharged. -/
theorem bsNearbyMap_isIso_of_descent (hp : TauCeti.DeltaRing.IsPerfect p P.obj.carrier)
    (hR : TauCeti.Perfectoid.IsIntegralPerfectoid p (P.obj.carrier ⧸ P.obj.prism.ideal))
    (o : P.obj.prism.Orientation) (hs : SmoothPadic P X) (r : ℕ+)
    (hf : IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (fixedUnit P X r)))
    (ha : IsIso ((formalSheaf X).mapDerivedCategory.map
      ((arcUnit X).app (Q.obj (fixedPresheaf P X r)))))
    (hg : IsIso ((formalSheaf X).mapDerivedCategory.map ((genericUnit X).app
      ((arcSections X).obj (Q.obj (fixedPresheaf P X r)))))) :
    ∃ _ : IsIso (fixedDescent P X hs r o), IsIso (bsNearbyMap P hp hR o X hs r) :=
  bsNearbyMap_isIso X hp hR o hs r (generic_isCocontinuous X) hf ha hg

end Comparison

end Masullo.Foundations.PrismaticSite.AdicConstants
