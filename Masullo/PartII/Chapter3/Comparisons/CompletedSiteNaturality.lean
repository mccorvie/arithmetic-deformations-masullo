module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteNaturality_Tests
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise

/-!
# Naturality of the completed comparisons for maps of smooth schemes

Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10), for an arbitrary map `g : Y ⟶ X`
of smooth `A₀`-schemes. No étaleness is assumed, and no `I`-crystallinity.

On `C_A^et` the pullback is `etalePullback`, which exists before completion. On `C_A^fac` only the
restriction along étale maps exists before completion. Here we construct the pullback on the derived
`(p, I)`-completion, from the restriction of smooth tests: both `C_A^fac(X)` and `C_A^et(X)` receive
a map from the derived limit over the smooth tests of `X`, and these maps become isomorphisms after
completion. The completion unit and the first equivalence are natural for these pullbacks.

For the second equivalence we prove that naturality along `g` for `C_A^et`, naturality for
`C_A^fac`, and one equation on the smooth tests before completion are equivalent. The equation
itself is not proved here.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison UncompletedSiteCompletion StringCobar
open Masullo.ADIV.PrimeComparison.Prismatic PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] SmoothOver.smooth

universe u

section Limits

variable (A : Type u) [CommRing A]
variable {S T U : Type (u + 1)} [Category.{u} S] [Category.{u} T] [Category.{u} U]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T] [EssentiallySmall.{u} U]

-- The laws for the pullback of derived limits are adapted from the private ones of
-- `SmoothSiteFunctorFunc`.
private theorem limitPullback_id :
    limitPullback A (𝟭 S) = 𝟙 (DerivedCategory.Plus.Q ⋙ derivedLimit A S) := by
  symm
  refine limitPullback_unique A (𝟭 S) (NatTrans.ext (funext fun K => ?_))
  have h : (limitRestriction (V := ModuleCat.{u} A) (𝟭 S)).mapCochainComplexPlus.app K =
      𝟙 _ :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => limit.hom_ext fun j =>
      (limit.pre_π (K.obj.X n) (𝟭 S) j).trans (Category.id_comp _).symm)
  let unit := (lim : (S ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app K
  change unit ≫ 𝟙 _ = DerivedCategory.Plus.Q.map
    ((limitRestriction (V := ModuleCat.{u} A) (𝟭 S)).mapCochainComplexPlus.app K) ≫ unit
  rw [h, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The pullbacks of derived limits along functors of
index categories compose. -/
theorem limitPullback_comp (v : U ⥤ T) (w : T ⥤ S) :
    limitPullback A (v ⋙ w) =
      limitPullback A w ≫ Functor.whiskerLeft (reindex A w).mapCochainComplexPlus
        (limitPullback A v) := by
  symm
  refine limitPullback_unique A (v ⋙ w) (NatTrans.ext (funext fun K => ?_))
  have hvw : (limitRestriction (V := ModuleCat.{u} A) w).mapCochainComplexPlus.app K ≫
      (limitRestriction (V := ModuleCat.{u} A) v).mapCochainComplexPlus.app
        ((reindex A w).mapCochainComplexPlus.obj K) =
      (limitRestriction (V := ModuleCat.{u} A) (v ⋙ w)).mapCochainComplexPlus.app K :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
      limit.pre_pre (K.obj.X n) w v)
  have hw := NatTrans.congr_app (limitPullback_fac A w) K
  have hv := NatTrans.congr_app (limitPullback_fac A v) ((reindex A w).mapCochainComplexPlus.obj K)
  let t := (limitPullback A v).app ((reindex A w).mapCochainComplexPlus.obj K)
  let r := DerivedCategory.Plus.Q.map
    ((limitRestriction (V := ModuleCat.{u} A) w).mapCochainComplexPlus.app K)
  have hfinal : r ≫ (familyRestriction A v).app ((reindex A w).mapCochainComplexPlus.obj K) =
      (familyRestriction A (v ⋙ w)).app K :=
    (Category.assoc r _ _).symm.trans (congrArg (· ≫ _)
      ((DerivedCategory.Plus.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Plus.Q.map hvw)))
  let unit := (lim : (S ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app K
  change unit ≫ ((limitPullback A w).app K ≫ t) = (familyRestriction A (v ⋙ w)).app K
  exact (Category.assoc unit _ t).symm.trans ((congrArg (· ≫ t) hw).trans
    ((Category.assoc r _ t).trans ((congrArg (r ≫ ·) hv).trans hfinal)))

private theorem limitPullback_congr {v w : T ⥤ S} (h : v = w)
    (K : CochainComplex.Plus (S ⥤ ModuleCat.{u} A)) :
    HEq ((limitPullback A v).app K) ((limitPullback A w).app K) := by
  subst w
  rfl

end Limits

section Tests

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  {X Y Z : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

private theorem functor_ext {C : Type*} [Category* C] {F H : C ⥤ SmoothChart X.structureMap}
    (h : ∀ c, F.obj c = H.obj c) (hP : F ⋙ SmoothChart.toPresentation X.structureMap =
      H ⋙ SmoothChart.toPresentation X.structureMap) : F = H := by
  refine CategoryTheory.Functor.ext h fun c d s => SmoothChart.Hom.ext ?_
  let P := SmoothChart.toPresentation X.structureMap
  change P.map (F.map s) = P.map (eqToHom (h c) ≫ H.map s ≫ eqToHom (h d).symm)
  simp only [Functor.map_comp, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom hP s

private theorem postcompose_id :
    SmoothChart.postcompose (SmoothOver.map (𝟙 X)) (SmoothOver.map_structureMap (𝟙 X)) =
      𝟭 (SmoothChart X.structureMap) := by
  refine functor_ext (fun C => ?_) rfl
  cases C
  exact (SmoothChart.mk.injEq _ _ _ _ _ _).mpr ⟨rfl, heq_of_eq (Category.comp_id _)⟩

private theorem postcompose_comp (g : Z ⟶ Y) (h : Y ⟶ X) :
    SmoothChart.postcompose (SmoothOver.map (g ≫ h)) (SmoothOver.map_structureMap (g ≫ h)) =
      SmoothChart.postcompose (SmoothOver.map g) (SmoothOver.map_structureMap g) ⋙
        SmoothChart.postcompose (SmoothOver.map h) (SmoothOver.map_structureMap h) :=
  functor_ext (fun C => (SmoothChart.mk.injEq _ _ _ _ _ _).mpr
    ⟨rfl, heq_of_eq (Category.assoc C.point _ _).symm⟩) rfl

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Restriction of smooth tests along the identity is
the identity, for every complex of diagrams on presentations. -/
theorem testRestriction_id (K : CochainComplex.Plus (Presentation (A ⧸ G.I) ⥤ ModuleCat.{u} A)) :
    (testRestriction (𝟙 X)).app K = 𝟙 ((testLimit X).obj K) :=
  (eq_of_heq (limitPullback_congr A (postcompose_id (X := X)) _)).trans
    (NatTrans.congr_app (limitPullback_id A) _)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Restriction of smooth tests along a composite is the
composite of the restrictions, for every complex of diagrams on presentations. -/
theorem testRestriction_comp (g : Z ⟶ Y) (h : Y ⟶ X)
    (K : CochainComplex.Plus (Presentation (A ⧸ G.I) ⥤ ModuleCat.{u} A)) :
    (testRestriction (g ≫ h)).app K = (testRestriction h).app K ≫ (testRestriction g).app K :=
  (eq_of_heq (limitPullback_congr A (postcompose_comp g h) _)).trans
    (NatTrans.congr_app (limitPullback_comp A _ _) _)

end Tests

section First

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)
  {X Y Z : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

section Paste

variable {C : Type*} [Category* C]

private theorem square_ext {T T' S S' E E' : C} {t : T ⟶ S} {t' : T' ⟶ S'} {r : T ⟶ T'}
    {s : S ⟶ S'} {c : S ⟶ E} {c' : S' ⟶ E'} {e : E ⟶ E'} (ht : IsIso t)
    (hs : t ≫ s = r ≫ t') (he : r ≫ t' ≫ c' = (t ≫ c) ≫ e) : c ≫ e = s ≫ c' := by
  rw [← cancel_epi t, ← Category.assoc, ← he, ← Category.assoc t, hs, Category.assoc]

end Paste

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Pullback on `LΛ_(p,I) C_A^et` along an arbitrary map
of smooth `A₀`-schemes: the derived completion of the pullback of the big étale hypersheaf. -/
@[expose] def etalePullbackAt (g : Y ⟶ X) :
    (completeAtPrime G p).obj (etaleCohomology X.structureMap N k) ⟶
      (completeAtPrime G p).obj (etaleCohomology Y.structureMap N k) :=
  (completeAtPrime G p).map (etalePullback N k g)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Pullback on `LΛ_(p,I) C_A^fac` along an arbitrary
map of smooth `A₀`-schemes. Both sides are computed by the derived limits over smooth tests, on
which the pullback is composition of the tests with `g`. The comparison with `C_A^et` or with
prismatic cohomology does not enter the formula. -/
@[expose] def sitePullbackAt (g : Y ⟶ X) :
    (completeAtPrime G p).obj (siteCohomology X.structureMap N k) ⟶
      (completeAtPrime G p).obj (siteCohomology Y.structureMap N k) :=
  haveI := completeAtPrime_testsToSite_isIso N k p X
  inv ((completeAtPrime G p).map (testsToSite N k X)) ≫
    (completeAtPrime G p).map ((testRestriction g).app (beforeCompletion N k)) ≫
      (completeAtPrime G p).map (testsToSite N k Y)

/-- The pullback on the factorial side is induced by composition of smooth tests. -/
theorem sitePullbackAt_tests (g : Y ⟶ X) :
    (completeAtPrime G p).map (testsToSite N k X) ≫ sitePullbackAt N k p g =
      (completeAtPrime G p).map ((testRestriction g).app (beforeCompletion N k)) ≫
        (completeAtPrime G p).map (testsToSite N k Y) := by
  have := completeAtPrime_testsToSite_isIso N k p X
  exact IsIso.hom_inv_id_assoc _ _

/-- The pullback on the factorial side is the only map induced by composition of smooth tests. -/
theorem sitePullbackAt_unique (g : Y ⟶ X)
    (t : (completeAtPrime G p).obj (siteCohomology X.structureMap N k) ⟶
      (completeAtPrime G p).obj (siteCohomology Y.structureMap N k))
    (ht : (completeAtPrime G p).map (testsToSite N k X) ≫ t =
      (completeAtPrime G p).map ((testRestriction g).app (beforeCompletion N k)) ≫
        (completeAtPrime G p).map (testsToSite N k Y)) : t = sitePullbackAt N k p g := by
  have := completeAtPrime_testsToSite_isIso N k p X
  exact (cancel_epi _).mp (ht.trans (sitePullbackAt_tests N k p g).symm)

/-- On the étale side the pullback is induced by composition of smooth tests. -/
theorem etalePullbackAt_tests (g : Y ⟶ X) :
    (completeAtPrime G p).map (testsToEtale N k X) ≫ etalePullbackAt N k p g =
      (completeAtPrime G p).map ((testRestriction g).app (beforeCompletion N k)) ≫
        (completeAtPrime G p).map (testsToEtale N k Y) := by
  let B := completeAtPrime G p
  exact (B.map_comp _ _).symm.trans ((congrArg B.map (testsToEtale_naturality N k g)).symm.trans
    (B.map_comp _ _))

/-- On the étale side the pullback is the only map induced by composition of smooth tests. -/
theorem etalePullbackAt_unique (g : Y ⟶ X)
    (t : (completeAtPrime G p).obj (etaleCohomology X.structureMap N k) ⟶
      (completeAtPrime G p).obj (etaleCohomology Y.structureMap N k))
    (ht : (completeAtPrime G p).map (testsToEtale N k X) ≫ t =
      (completeAtPrime G p).map ((testRestriction g).app (beforeCompletion N k)) ≫
        (completeAtPrime G p).map (testsToEtale N k Y)) : t = etalePullbackAt N k p g := by
  have := completeAtPrime_testsToEtale_isIso N k p X
  exact (cancel_epi _).mp (ht.trans (etalePullbackAt_tests N k p g).symm)

/-- Pullback along the identity on the factorial side. -/
theorem sitePullbackAt_id : sitePullbackAt N k p (𝟙 X) = 𝟙 _ := by
  refine (sitePullbackAt_unique N k p (𝟙 X) (𝟙 _) ?_).symm
  rw [testRestriction_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Pullback along a composite on the factorial side. -/
theorem sitePullbackAt_comp (g : Z ⟶ Y) (h : Y ⟶ X) :
    sitePullbackAt N k p (g ≫ h) = sitePullbackAt N k p h ≫ sitePullbackAt N k p g := by
  refine (sitePullbackAt_unique N k p (g ≫ h) _ ?_).symm
  rw [testRestriction_comp, Functor.map_comp, ← Category.assoc, sitePullbackAt_tests,
    Category.assoc, sitePullbackAt_tests, Category.assoc]

/-- Pullback along the identity on the étale side. -/
theorem etalePullbackAt_id : etalePullbackAt N k p (𝟙 X) = 𝟙 _ := by
  refine (etalePullbackAt_unique N k p (𝟙 X) (𝟙 _) ?_).symm
  rw [testRestriction_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Pullback along a composite on the étale side. -/
theorem etalePullbackAt_comp (g : Z ⟶ Y) (h : Y ⟶ X) :
    etalePullbackAt N k p (g ≫ h) = etalePullbackAt N k p h ≫ etalePullbackAt N k p g := by
  refine (etalePullbackAt_unique N k p (g ≫ h) _ ?_).symm
  rw [testRestriction_comp, Functor.map_comp, ← Category.assoc, etalePullbackAt_tests,
    Category.assoc, etalePullbackAt_tests, Category.assoc]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The completion unit `C_A^et → LΛ_(p,I) C_A^et` is
natural for arbitrary maps of smooth `A₀`-schemes. -/
theorem etale_completionUnit_naturality (g : Y ⟶ X) :
    DerivedCategory.Plus.ι.map (etalePullback N k g) ≫
        (primeCompletionUnitO G p).app
          (DerivedCategory.Plus.ι.obj (etaleCohomology Y.structureMap N k)) =
      (primeCompletionUnitO G p).app
          (DerivedCategory.Plus.ι.obj (etaleCohomology X.structureMap N k)) ≫
        etalePullbackAt N k p g :=
  (primeCompletionUnitO G p).naturality (DerivedCategory.Plus.ι.map (etalePullback N k g))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The completion unit `C_A^fac → LΛ_(p,I) C_A^fac` is
natural for arbitrary maps of smooth `A₀`-schemes, on the smooth tests. Before completion the
library has no pullback on `C_A^fac` along a map which is not étale, so the square starts at the
derived limit over the smooth tests of `X`. -/
theorem site_completionUnit_naturality (g : Y ⟶ X) :
    DerivedCategory.Plus.ι.map (testsToSite N k X) ≫
        (primeCompletionUnitO G p).app
          (DerivedCategory.Plus.ι.obj (siteCohomology X.structureMap N k)) ≫
          sitePullbackAt N k p g =
      DerivedCategory.Plus.ι.map ((testRestriction g).app (beforeCompletion N k)) ≫
        DerivedCategory.Plus.ι.map (testsToSite N k Y) ≫
          (primeCompletionUnitO G p).app
            (DerivedCategory.Plus.ι.obj (siteCohomology Y.structureMap N k)) := by
  let ι := DerivedCategory.Plus.ι (C := ModuleCat.{u} A)
  let η := primeCompletionUnitO G p
  let T := beforeCompletion N k
  have h₁ : ι.map (testsToSite N k X) ≫ η.app _ =
      η.app _ ≫ (completeAtPrime G p).map (testsToSite N k X) :=
    η.naturality (ι.map (testsToSite N k X))
  have h₂ : ι.map (testsToSite N k Y) ≫ η.app _ =
      η.app _ ≫ (completeAtPrime G p).map (testsToSite N k Y) :=
    η.naturality (ι.map (testsToSite N k Y))
  have h₃ : ι.map ((testRestriction g).app T) ≫ η.app _ =
      η.app _ ≫ (completeAtPrime G p).map ((testRestriction g).app T) :=
    η.naturality (ι.map ((testRestriction g).app T))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sitePullbackAt N k p g) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sitePullbackAt_tests N k p g)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂.symm)))))))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). The first equivalence
`LΛ_(p,I) C_A^fac ≃ LΛ_(p,I) C_A^et` is natural for arbitrary maps `g : Y ⟶ X` of smooth
`A₀`-schemes, for either choice of the algebra of fractions. -/
theorem factorialEtaleIso_naturality (g : Y ⟶ X) :
    (factorialEtaleIso X.structureMap N k p).hom ≫ etalePullbackAt N k p g =
      sitePullbackAt N k p g ≫ (factorialEtaleIso Y.structureMap N k p).hom := by
  let B := completeAtPrime G p
  have h (W : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))) :
      B.map (testsToSite N k W) ≫ (factorialEtaleIso W.structureMap N k p).hom =
        B.map (testsToEtale N k W) :=
    (congrArg (_ ≫ ·) (factorialEtaleIso_hom W.structureMap N k p)).trans
      ((B.map_comp _ _).symm.trans (congrArg B.map (testsToSite_facToEt N k W)))
  refine square_ext (completeAtPrime_testsToSite_isIso N k p X) (sitePullbackAt_tests N k p g) ?_
  refine (congrArg (_ ≫ ·) (h Y)).trans ((etalePullbackAt_tests N k p g).symm.trans ?_)
  exact (congrArg (· ≫ etalePullbackAt N k p g) (h X)).symm

/-- Naturality of the inverse of the first equivalence. -/
theorem factorialEtaleIso_inv_naturality (g : Y ⟶ X) :
    (factorialEtaleIso X.structureMap N k p).inv ≫ sitePullbackAt N k p g =
      etalePullbackAt N k p g ≫ (factorialEtaleIso Y.structureMap N k p).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, factorialEtaleIso_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end First

section Second

section Paste

variable {C D : Type*} [Category* C] [Category* D]

private theorem hom_ext_unit (P : C ⥤ D) [P.Full] [P.Faithful] {S X Y : C} {Z : D} {i : S ⟶ X}
    (hi : Function.Injective fun q : X ⟶ Y => i ≫ q) (e : P.obj Y ≅ Z) {t t' : P.obj X ⟶ Z}
    (h : P.map i ≫ t = P.map i ≫ t') : t = t' := by
  rw [← cancel_mono e.inv]
  obtain ⟨g, hg⟩ := P.map_surjective (t ≫ e.inv)
  obtain ⟨g', hg'⟩ := P.map_surjective (t' ≫ e.inv)
  have h₀ : g = g' := hi (P.map_injective (by
    rw [P.map_comp, P.map_comp, hg, hg', ← Category.assoc, h, Category.assoc]))
  rw [← hg, ← hg', h₀]

-- Replace the source of a square along natural isomorphisms.
private theorem square_iff {X X' Y Y' Z Z' : C} (a : X ≅ Y) (a' : X' ≅ Y') {r : X ⟶ X'}
    {s : Y ⟶ Y'} {c : X ⟶ Z} {c' : X' ⟶ Z'} {t : Z ⟶ Z'} (h : a.hom ≫ s = r ≫ a'.hom) :
    (a.inv ≫ c) ≫ t = s ≫ a'.inv ≫ c' ↔ c ≫ t = r ≫ c' := by
  have h' : a.inv ≫ r = s ≫ a'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc s, ← h', Category.assoc, Category.assoc, cancel_epi]

end Paste

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  {X Y Z : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "P₀" => completedBP p (JointCompletion.normalization J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map of formal schemes `Y_p^(1) ⟶ X_p^(1)` over
`B̄` attached to an arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes. -/
@[expose] def adamsMap (g : Y ⟶ X) :
    adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J Y.structureMap) ⟶
      adamsOver p (JointCompletion.normalization J)
        (JointCompletion.structureMap J X.structureMap) :=
  AdamsPullback.map (SmoothOver.map g) _ _ (JointCompletion.normalization J) p
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SmoothOver.map_structureMap g)))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The geometric pullback
`RΓ_Δ(X_p^(1)/B) ⟶ RΓ_Δ(Y_p^(1)/B)` along an arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes. -/
@[expose] def prismaticPullback (g : Y ⟶ X) :
    RGammaDelta P₀ (adamsOver p (JointCompletion.normalization J)
      (JointCompletion.structureMap J X.structureMap)) ⟶
      RGammaDelta P₀ (adamsOver p (JointCompletion.normalization J)
        (JointCompletion.structureMap J Y.structureMap)) :=
  deltaPullback P₀ (adamsMap N p J g)

/-- Maps from the raised completion of `C_A^fac(X)` to the prismatic cohomology of `Y_p^(1)` are
determined on the derived limit over the smooth tests of `X`, before completion. -/
theorem tests_hom_ext {t t' : (raise A).obj ((completeAtPrime G p).obj
      (siteCohomology X.structureMap N k)) ⟶
      (V).obj ((Rs).obj (RGammaDelta P₀ (adamsOver p (JointCompletion.normalization J)
        (JointCompletion.structureMap J Y.structureMap))))}
    (h : (raise A).map (DerivedCategory.Plus.ι.map (testsToSite N k X) ≫
        (primeCompletionUnitO G p).app
          (DerivedCategory.Plus.ι.obj (siteCohomology X.structureMap N k))) ≫ t =
      (raise A).map (DerivedCategory.Plus.ι.map (testsToSite N k X) ≫
        (primeCompletionUnitO G p).app
          (DerivedCategory.Plus.ι.obj (siteCohomology X.structureMap N k))) ≫ t') : t = t' := by
  have := SmallModel.raise_full (R := A)
  have := SmallModel.raise_faithful (R := A)
  let η := primeCompletionUnitO G p
  let T := (testLimit X).obj (beforeCompletion N k)
  have hi := completeAtPrime_testsToSite_isIso N k p X
  have hr := (completion_reflection (Ideal.span {(p.val : A)} ⊔ G.I)
    ((Submodule.fg_span_singleton _).sup (prismFg_I G)) (DerivedCategory.Plus.ι.obj T)).2 _
      (restricted_complete Y.structureMap N k p)
  refine hom_ext_unit (raise A) ?_
    ((restrictRaise (algebraMap A Â)).app (Kp Y.structureMap N k p) ≪≫
    (V).mapIso (canonicalAlpha Y.structureMap N k p J).symm) h
  intro a b hab
  have e : DerivedCategory.Plus.ι.map (testsToSite N k X) ≫ η.app _ =
      η.app (DerivedCategory.Plus.ι.obj T) ≫ (completeAtPrime G p).map (testsToSite N k X) :=
    η.naturality (DerivedCategory.Plus.ι.map (testsToSite N k X))
  apply (cancel_epi ((completeAtPrime G p).map (testsToSite N k X))).mp
  apply hr.injective
  have h₁ := (congrArg (· ≫ a) e).symm.trans (hab.trans (congrArg (· ≫ b) e))
  exact (Category.assoc _ _ _).symm.trans (h₁.trans (Category.assoc _ _ _))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Naturality of the second equivalence along
`g : Y ⟶ X` for the pullback of `C_A^et` is the same as naturality of the comparison of the
factorial site for the pullback of `C_A^fac`. -/
theorem etaleComparison_natural_iff_site (g : Y ⟶ X) :
    (etaleComparison X.structureMap N k p J).hom ≫
        (V).map ((Rs).map (prismaticPullback N p J g)) =
      (raise A).map (etalePullbackAt N k p g) ≫ (etaleComparison Y.structureMap N k p J).hom ↔
    (siteComparison X.structureMap N k p J).hom ≫
        (V).map ((Rs).map (prismaticPullback N p J g)) =
      (raise A).map (sitePullbackAt N k p g) ≫ (siteComparison Y.structureMap N k p J).hom :=
  square_iff ((raise A).mapIso (factorialEtaleIso X.structureMap N k p))
    ((raise A).mapIso (factorialEtaleIso Y.structureMap N k p))
    (((raise A).map_comp _ _).symm.trans ((congrArg (raise A).map
      (factorialEtaleIso_naturality N k p g)).trans ((raise A).map_comp _ _)))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Naturality of the comparison of the factorial site
along `g : Y ⟶ X` is an equation between maps out of the derived limit over the smooth tests of `X`,
before completion. -/
theorem siteComparison_natural_iff_tests (g : Y ⟶ X) :
    (siteComparison X.structureMap N k p J).hom ≫
        (V).map ((Rs).map (prismaticPullback N p J g)) =
      (raise A).map (sitePullbackAt N k p g) ≫ (siteComparison Y.structureMap N k p J).hom ↔
    (raise A).map (DerivedCategory.Plus.ι.map (testsToSite N k X) ≫
        (primeCompletionUnitO G p).app
          (DerivedCategory.Plus.ι.obj (siteCohomology X.structureMap N k))) ≫
        (siteComparison X.structureMap N k p J).hom ≫
          (V).map ((Rs).map (prismaticPullback N p J g)) =
      (raise A).map (DerivedCategory.Plus.ι.map ((testRestriction g).app (beforeCompletion N k)) ≫
        DerivedCategory.Plus.ι.map (testsToSite N k Y) ≫
          (primeCompletionUnitO G p).app
            (DerivedCategory.Plus.ι.obj (siteCohomology Y.structureMap N k))) ≫
        (siteComparison Y.structureMap N k p J).hom := by
  have e : (raise A).map (DerivedCategory.Plus.ι.map (testsToSite N k X) ≫
        (primeCompletionUnitO G p).app
          (DerivedCategory.Plus.ι.obj (siteCohomology X.structureMap N k))) ≫
        (raise A).map (sitePullbackAt N k p g) =
      (raise A).map (DerivedCategory.Plus.ι.map ((testRestriction g).app (beforeCompletion N k)) ≫
        DerivedCategory.Plus.ι.map (testsToSite N k Y) ≫
          (primeCompletionUnitO G p).app
            (DerivedCategory.Plus.ι.obj (siteCohomology Y.structureMap N k))) :=
    ((raise A).map_comp _ _).symm.trans (congrArg (raise A).map
      ((Category.assoc _ _ _).trans (site_completionUnit_naturality N k p g)))
  refine ⟨fun h => (congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) e)), fun h => tests_hom_ext N k p J (h.trans ?_)⟩
  exact (congrArg (· ≫ _) e).symm.trans (Category.assoc _ _ _)

end Second

end Masullo.ADIV.CompletedEtaleComparison
