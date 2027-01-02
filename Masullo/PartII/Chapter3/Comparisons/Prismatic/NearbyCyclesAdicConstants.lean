module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants_Composition
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants_Reduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Maps
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants_Local

/-!
# Constant coefficients on the analytic étale site

Complete, Theorem II.3.8.4.1, pp. 211–212. The constants hypothesis of
`bsNearbyMap_isIso_of_parts` follows if every big étale covering sieve on
Spec(T[1/p]) pulls back to a covering sieve for `JAdic`. The proof restricts
the unit on formal models to the analytic basis via affine tests and uses
`arcSectionsIso_unit`. There is no comparison of the two covering families.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory AlgebraicGeometry ArcTopology
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large Big.enough

universe u

section Transfer

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  (F : A ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

private theorem unit_transfer {M N : DerivedCategory A} {U V : DerivedCategory B}
    (f : M ⟶ N) (g : U ⟶ V)
    (i : F.mapDerivedCategory.obj M ≅ G.mapDerivedCategory.obj U)
    (j : F.mapDerivedCategory.obj N ≅ G.mapDerivedCategory.obj V)
    (e : F.mapDerivedCategory.map f ≫ j.hom = i.hom ≫ G.mapDerivedCategory.map g)
    (hg : IsIso ((G ⋙ L).mapDerivedCategory.map g)) :
    IsIso ((F ⋙ L).mapDerivedCategory.map f) := by
  have h : IsIso (L.mapDerivedCategory.map (G.mapDerivedCategory.map g)) :=
    (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso G L) g).mpr hg
  apply (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso F L) f).mp
  have hc : IsIso (L.mapDerivedCategory.map (F.mapDerivedCategory.map f) ≫
      L.mapDerivedCategory.map j.hom) := by
    rw [← Functor.map_comp, e, Functor.map_comp]
    infer_instance
  change IsIso (L.mapDerivedCategory.map (F.mapDerivedCategory.map f))
  exact IsIso.of_isIso_comp_right _ (L.mapDerivedCategory.map j.hom)

end Transfer

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The actual arc unit on finite
constants becomes invertible on the analytic site under étale cover lifting. -/
theorem arcUnit_isIso (h : (generic X).IsCocontinuous (JAdic (eta X)) Scheme.etaleTopology)
    (m : ℕ) [NeZero m] :
    IsIso ((analyticPull X).mapDerivedCategory.map ((arcUnit X).app (modelCoefficients X m))) := by
  obtain ⟨e⟩ := generic_iso X
  have k := (Functor.IsCocontinuous.iff_of_iso e).mp h
  have hu := puncturedUnit_local (JAdic (eta X)) p m (tests X ⋙ testRing X) k
  let L := restrictPresheaf (tests X) ⋙ presheafToSheaf (JAdic (eta X)) AddCommGrpCat.{u+1}
  exact unit_transfer (restrictPresheaf (testModel X)) (restrictPresheaf (testRing X)) L
    ((arcUnit X).app (modelCoefficients X m)) (puncturedUnit p m)
    (constantsIso X m) (arcSectionsIso X m) (arcSectionsIso_unit X m) hu

/-- The constants hypothesis at the specified exponent in the nearby cycles comparison. -/
theorem constants_isIso (h : (generic X).IsCocontinuous (JAdic (eta X)) Scheme.etaleTopology)
    (r : ℕ+) :
    IsIso ((analyticPull X).mapDerivedCategory.map ((arcUnit X).app
      ((singleFunctor _ 0).obj ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p ^ r.val))))))) :=
  arcUnit_isIso X h (p ^ r.val)

/-- After analytic sheafification the transition is still the ordinary quotient map. -/
theorem analyticStep_eq (r : ℕ+) :
    analyticStep P X r = (singleFunctor _ 0).map
      ((constantSheaf (JAdic (eta X)) AddCommGrpCat.{u+1}).map
        (AddCommGrpCat.uliftFunctor.{u+1, 0}.map (AddCommGrpCat.ofHom (reduction p r)))) := by
  have e := ((analyticPull X).mapDerivedCategorySingleFunctor 0).hom.naturality
    ((modelConstant P X).map (AddCommGrpCat.ofHom (reduction p r)))
  dsimp only [analyticStep]
  rw [modelConstantStep_eq]
  exact (congrArg (_ ≫ ·) e).trans (Iso.inv_hom_id_assoc
    (((analyticPull X).mapDerivedCategorySingleFunctor 0).app _)
    ((analyticPull X ⋙ singleFunctor _ 0).map
      ((modelConstant P X).map (AddCommGrpCat.ofHom (reduction p r)))))

section Geometry

/-- On a rational chart of a formal affine open, a family of finite étale
charts covering the supports away from p gives a covering sieve. The last
rational map is the identity, so this also checks the basis condition. -/
theorem cover_of_finite (U : AdicEt (eta X))
    {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (j : (models P).obj (op R) ⟶ X) (hr : IsAdicComplete (Ideal.span {(p : R)}) R)
    (hj : ∀ n, IsOpenImmersion (j.app n)) (a : R ⟶ (ULift.down U.unop).obj.obj)
    (ha : RationalChart (P := P) a) (he : (models P).map a.op ≫ j = (ULift.down U.unop).obj.val)
    (S : Sieve ((generic X).obj U))
    (h : ∀ q : PrimeSpectrum (ULift.down U.unop).obj.obj, ↑p ∉ q.asIdeal →
      ∃ (B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
        (b : (ULift.down U.unop).obj.obj ⟶ B), FiniteEtaleChart (P := P) b ∧
        RingHom.ker b.hom.toRingHom ≤ q.asIdeal ∧ S (onSpec b)) :
    S.functorPullback (generic X) ∈ JAdic (eta X) U := by
  apply cover_of_etale_refinement
  intro W _ _ _ _ hw _ x
  have hp : (p : W) ≠ 0 := fun e ↦ zero_ne_one (hw.2.1.left (by simp only [e, zero_mul]))
  have hx : x p ≠ 0 := by rwa [map_natCast]
  obtain ⟨B, b, hb, hk, hs⟩ := h ⟨RingHom.ker x, RingHom.ker_isPrime x⟩ hx
  refine ⟨_, B, 𝟙 _, b, x, rationalChart_id P _ ha.1, rfl, hb, hk, ?_, ?_⟩
  · rw [Category.id_comp]
    refine ⟨R, _, B, j, hr, hj, a, b, 𝟙 _, ha, hb, rationalChart_id P _ hb.1, ?_⟩
    change _ = (models P).map b.op ≫ (ULift.down U.unop).obj.val
    rw [Category.comp_id, op_comp, Functor.map_comp, Category.assoc, he]
  · erw [Category.id_comp b]
    exact hs

/-- It suffices to represent the rational bounds used on Zariski covers,
and to refine the other étale sieves near complete points by finite étale
charts. Both conditions concern the analytic basis over X. -/
theorem lifts_of_refinements (hb : ∀ U : AdicEt (eta X), HasBounds U)
    (he : ∀ (U : AdicEt (eta X)) (S : Sieve ((generic X).obj U)),
      S ∈ Scheme.etaleTopology _ → S ∉ Scheme.zariskiTopology _ → HasEtaleRefinement U S) :
    (generic X).IsCocontinuous (JAdic (eta X)) Scheme.etaleTopology where
  cover_lift {U S} hs := by
    by_cases h : S ∈ Scheme.zariskiTopology _
    · exact cover_of_zariski U (hb U) S h
    · exact cover_of_etale_refinement U S (he U S hs h)

end Geometry

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Apply the comparison criterion
with the constants hypothesis replaced by lifting étale covering sieves. -/
theorem bsNearbyMap_isIso (hp : TauCeti.DeltaRing.IsPerfect p P.obj.carrier)
    (hR : TauCeti.Perfectoid.IsIntegralPerfectoid p (P.obj.carrier ⧸ P.obj.prism.ideal))
    (o : P.obj.prism.Orientation) (hs : SmoothPadic P X) (r : ℕ+)
    (h : (generic X).IsCocontinuous (JAdic (eta X)) Scheme.etaleTopology)
    (hf : IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (fixedUnit P X r)))
    (ha : IsIso ((formalSheaf X).mapDerivedCategory.map
      ((arcUnit X).app (Q.obj (fixedPresheaf P X r)))))
    (hg : IsIso ((formalSheaf X).mapDerivedCategory.map ((genericUnit X).app
      ((arcSections X).obj (Q.obj (fixedPresheaf P X r)))))) :
    ∃ _ : IsIso (fixedDescent P X hs r o), IsIso (bsNearbyMap P hp hR o X hs r) :=
  bsNearbyMap_isIso_of_parts P hp hR o X hs r (constants_isIso X h r) hf ha hg

end Masullo.Foundations.PrismaticSite.AdicConstants
