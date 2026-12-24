module

public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Adic
import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Geometry_Imports

/-!
# Finite étale maps on the small analytic site

Paper: Complete, I.3.5.3.1–2, pp. 102–104. We use the affinoid test for
finiteness. Over every strongly noetherian Tate affinoid mapping to the
target the entire inverse image must be a finite étale affinoid, with the
integral closure as plus ring. The test is stable under composition and
base change. It implies TauCeti's target-local finite étale predicate.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open AnalyticSite AnalyticEtale

universe u

variable {X Y Z W : AdicSpace.{u}}

/-- Finite étale in terms of inverse images of strongly noetherian affinoids. -/
@[expose] def AffinoidFiniteEtale (f : Y ⟶ X) : Prop :=
  ∀ (A : TateChart.{u}), IsStronglyNoetherian A.R → ∀ a : A.space ⟶ X,
    ∃ (B : TateChart.{u}) (p : B.space ⟶ A.space) (q : B.space ⟶ Y),
      IsPullback p q a f ∧ FiniteChart p

section

private theorem strong {A B : TateChart.{u}} {p : B.space ⟶ A.space}
    (h : FiniteChart p) [IsStronglyNoetherian A.R] : IsStronglyNoetherian B.R :=
  (Pair.Hom.IsFiniteEtale.isFinite h).isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian

/-- A finite étale map of pairs passes the test by the completed tensor product. -/
theorem affinoidFiniteEtale_of_chart {A C : TateChart.{u}} {g : C.space ⟶ A.space}
    (hg : FiniteChart g) : AffinoidFiniteEtale g := by
  intro B hB f
  let φ := ofPairHomEquiv A.sheaf B.sheaf f
  let ψ := ofPairHomEquiv A.sheaf C.sheaf g
  let := φ.toRingHom.toAlgebra
  let := ψ.toRingHom.toAlgebra
  have hφ : φ.toRingHom = algebraMap A.R B.R := rfl
  have hψ : ψ.toRingHom = algebraMap A.R C.R := rfl
  have : IsAdicHom (algebraMap A.R B.R) :=
    IsAdicHom.of_isTateRing (f := φ.toRingHom) φ.continuous_toRingHom
  have ht : IsTopologicallyFiniteType (algebraMap A.R C.R) :=
    (Pair.Hom.IsFiniteEtale.isFinite hg).isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom
  have := ht.isAdicHom
  let T := B.pair.completedTensor A.R C.pair
  have hT := isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_left
    B.pair C.pair isStablySheafyRing_of_isStronglyNoetherian ht
  have : IsTateRing (CompletedTensor A.R B.R C.R) :=
    IsTateRing.of_continuous (φ := (Pair.completedTensor.inl A.R B.pair C.pair).toRingHom)
      (Pair.completedTensor.inl A.R B.pair C.pair).continuous_toRingHom
  let D : TateChart.{u} := { R := CompletedTensor A.R B.R C.R, pair := T, sheaf := hT }
  let p := comapOfPair B.sheaf hT (Pair.completedTensor.inl A.R B.pair C.pair)
  let q := comapOfPair C.sheaf hT (Pair.completedTensor.inr A.R B.pair C.pair)
  have h : IsPullback p q f g := by
    simpa only [φ, ψ, comapOfPair_ofPairHomEquiv A.sheaf B.sheaf f,
      comapOfPair_ofPairHomEquiv A.sheaf C.sheaf g] using!
      affinoid_isPullback A.sheaf B.sheaf C.sheaf hT φ ψ hφ hψ
  refine ⟨D, p, q, h, ?_⟩
  · change (ofPairHomEquiv B.sheaf hT p).IsFiniteEtale
    rw [ofPairHomEquiv_comapOfPair]
    exact Pair.completedTensor.isFiniteEtale_inl φ hφ ψ hψ hg

theorem affinoidFiniteEtale_id (X : AdicSpace.{u}) : AffinoidFiniteEtale (𝟙 X) := by
  intro A _ a
  refine ⟨A, 𝟙 _, a, IsPullback.of_id_snd.flip, ?_⟩
  erw [FiniteChart, ofPairHomEquiv_id]
  exact Pair.Hom.isFiniteEtale_id _

theorem AffinoidFiniteEtale.comp {f : Z ⟶ Y} {g : Y ⟶ X}
    (hf : AffinoidFiniteEtale f) (hg : AffinoidFiniteEtale g) :
    AffinoidFiniteEtale (f ≫ g) := by
  intro A hA a
  obtain ⟨B, p, q, h, hp⟩ := hg A hA a
  obtain ⟨C, r, s, k, hr⟩ := hf B (strong hp) q
  exact ⟨C, r ≫ p, s, k.paste_horiz h, hr.comp hp⟩

theorem AffinoidFiniteEtale.baseChange {f : Y ⟶ X} {g : Z ⟶ X} {p : W ⟶ Y} {q : W ⟶ Z}
    (hg : AffinoidFiniteEtale g) (h : IsPullback p q f g) : AffinoidFiniteEtale p := by
  intro A hA a
  obtain ⟨B, r, s, k, hr⟩ := hg A hA (a ≫ f)
  exact ⟨B, r, _, k.of_bot' h, hr⟩

private theorem onOpen {f : Y ⟶ X} (hf : AffinoidFiniteEtale f) (V : Opens X.obj)
    (hv : V ∈ PreAdicSpace.propOpens X.obj PreAdicSpace.isStronglyNoetherianAffinoid) :
    IsFiniteEtale (restrictPreimage f V) := by
  obtain ⟨R, _, _, _, _, _, _, _, _, T, P, hP, ⟨e⟩⟩ :=
    (PreAdicSpace.isStronglyNoetherianAffinoid_iff _).mp
      ((PreAdicSpace.mem_propOpens_iff _).mp hv)
  have hR : IsStablySheafyRing.{u,u} R := isStablySheafyRing_of_isStronglyNoetherian
  have hT := hR.isSheafyRing.isSheafyForEveryPresentation T.isRingOfIntegralElements
  let A : TateChart.{u} := { R := R, pair := T, sheaf := hT }
  let E : A.space ≅ X.restrict V := (ofPairIsoOfPresentation T hT P hP) ≪≫
    ObjectProperty.isoMk PreAdicSpace.isAdic e.symm
  obtain ⟨B, p, q, k, hp⟩ := hf A (inferInstanceAs (IsStronglyNoetherian R))
    (E.hom ≫ X.ofRestrict V)
  have t : IsPullback (p ≫ E.hom) q (X.ofRestrict V) f :=
    k.of_iso (Iso.refl _) E (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  have h := isPullback_restrictPreimage f V
  rw [← h.isoIsPullback_hom_fst _ _ t]
  exact MorphismProperty.RespectsIso.precomp @IsFiniteEtale.{u} _ _
    (MorphismProperty.RespectsIso.postcomp @IsFiniteEtale.{u} _ _ hp.geom)

/-- The affinoid test implies the target-local finite étale condition of TauCeti. -/
theorem AffinoidFiniteEtale.geom {f : Y ⟶ X} (hf : AffinoidFiniteEtale f)
    (hX : X.IsLocallyNoetherianAnalytic) : IsFiniteEtale f := by
  choose V hv hx _ using fun x : X.obj => Opens.isBasis_iff_nbhd.mp
    hX.isBasis_stronglyNoetherianAffinoidOpens (U := ⊤) (Opens.mem_top x)
  refine IsFiniteEtale.of_iSup_eq_top (f := f) V ?_ fun x => ?_
  · exact top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  have eq : restrictPreimage f (V x) = ObjectProperty.homMk (f.hom.restrictPreimage (V x)) :=
    InducedCategory.hom_ext (restrictPreimage_hom _ _)
  rw [← eq]
  exact onOpen hf _ (hv x)

end

section Small

variable (X : AdicSpace.{u})

/-- The finite étale property on arrows of the small analytic site. -/
@[expose] def analyticFiniteEtale : MorphismProperty (AnalyticEtale X) :=
  fun _ _ f => AffinoidFiniteEtale ((toAdic X).map f)

instance analyticFiniteMult : (analyticFiniteEtale X).IsMultiplicative where
  id_mem U := by
    change AffinoidFiniteEtale ((toAdic X).map (𝟙 U))
    rw [(toAdic X).map_id]
    exact affinoidFiniteEtale_id _
  comp_mem f g hf hg := by
    change AffinoidFiniteEtale ((toAdic X).map (f ≫ g))
    rw [Functor.map_comp]
    exact AffinoidFiniteEtale.comp hf hg

theorem analyticFiniteChange (hX : X.IsLocallyNoetherianAnalytic) : (analyticFiniteEtale X).IsStableUnderBaseChange where
  of_isPullback {A B T S} {f g p q} h hg := by
    have := toAdic_preservesPullbacks hX
    exact AffinoidFiniteEtale.baseChange hg (h.map (toAdic X)).flip

theorem analyticEtaleMult (hX : X.IsLocallyNoetherianAnalytic) : (adicEtale (toAdic X)).IsMultiplicative where
  id_mem _ := etale_map hX _
  comp_mem _ _ _ _ := etale_map hX _

theorem analyticEtaleChange (hX : X.IsLocallyNoetherianAnalytic) : (adicEtale (toAdic X)).IsStableUnderBaseChange where
  of_isPullback _ _ := etale_map hX _

/-- Each transition satisfies the ambient analytic definition with plus rings. -/
theorem analyticFinite_le_adic (hX : X.IsLocallyNoetherianAnalytic) : analyticFiniteEtale X ≤ adicFiniteEtale (toAdic X) := by
  intro U V f hf
  exact AffinoidFiniteEtale.geom hf (V.etale.isLocallyNoetherianAnalytic_source hX)

/-- Paper: Complete, I.3.5.3.1, p. 102. Analytic input for BMS §5.2.
Every arrow over the base is étale by cancellation. -/
@[expose] def analyticData (hX : X.IsLocallyNoetherianAnalytic) : Data (AnalyticEtale X) where
  space := adicSpaces (toAdic X)
  etale := adicEtale (toAdic X)
  finiteEtale := analyticFiniteEtale X
  covering := fun _ _ f => Function.Surjective ((adicSpaces (toAdic X)).map f)
  covering_iff _ := Iff.rfl
  finite_le _ _ f _ := etale_map hX f
  etaleMult := analyticEtaleMult X hX
  etaleChange := analyticEtaleChange X hX
  finiteChange := analyticFiniteChange X hX

/-- This uses actual adic points, including non-classical points. -/
theorem analyticLift (hX : X.IsLocallyNoetherianAnalytic) {U V W T : AnalyticEtale X} {p : T ⟶ U} {q : T ⟶ V}
    {f : U ⟶ W} {g : V ⟶ W} (h : IsPullback p q f g)
    (x : (points (analyticData X hX)).obj U) (y : (points (analyticData X hX)).obj V)
    (hxy : (points (analyticData X hX)).map f x = (points (analyticData X hX)).map g y) :
    ∃ z : (points (analyticData X hX)).obj T,
      (points (analyticData X hX)).map p z = x ∧ (points (analyticData X hX)).map q z = y := by
  have := toAdic_preservesPullbacks hX
  exact exists_pullback_point (h.map (toAdic X)) (U.etale.isLocallyNoetherianAnalytic_source hX)
    (etale_map hX g) x y hxy

theorem analyticTransitionChange (hX : X.IsLocallyNoetherianAnalytic) : (analyticData X hX).transition.IsStableUnderBaseChange where
  of_isPullback {A B T S} {f g p q} h hg := by
    refine ⟨MorphismProperty.of_isPullback (P := (analyticData X hX).finiteEtale) h hg.1, ?_⟩
    rw [Data.covering_iff]
    intro x
    obtain ⟨y, hy⟩ := ((analyticData X hX).covering_iff _).mp hg.2
      ((points (analyticData X hX)).map f x)
    obtain ⟨z, hz, _⟩ := analyticLift X hX h.flip x y hy.symm
    exact ⟨z, hz⟩

/-- The ordinary topology in the construction agrees with the small analytic topology. -/
theorem analyticEtaleSite_eq (hX : X.IsLocallyNoetherianAnalytic) : EtaleSite (analyticData X hX) = topology X := by
  suffices families (analyticData X hX).etale (points (analyticData X hX)) = precoverage X from
    congrArg Precoverage.toGrothendieck this
  ext U R
  rw [mem_families, mem_precoverage]
  exact ⟨And.right, fun h => ⟨fun _ _ _ => etale_map hX _, h⟩⟩

end Small

end Masullo.Foundations.PrismaticSite.ProEtale
