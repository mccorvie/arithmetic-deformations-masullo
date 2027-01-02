module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent
import Masullo.Foundations.PrismaticSite.TestCompleteness
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.AffineAnd

/-!
# Descent for the Adams pullback and the special fibre (II.3.8.2.1 c8, target side)

Complete, Theorem II.3.8.2.1, p. 208 (TeX 17226–17261).

The special fibre `X_k` of a smooth `A₀`-scheme `X` is covered by the inverse images `U_k` of the
affine open subsets of `X`, and `adamsTwistIso` identifies the base change of the Adams pullback of
`X` with `X_k^(1)`. We transport `twistedDescent` along this identification and check that the
projections are the ones given by the Adams pullback of `U`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.OpenDescent
open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

universe u

section Adams

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- Paper: Complete Equation (II.3.8.2.1), p. 207. The ordinary special fibre `X_k`, as a scheme
over `k = S / p`. -/
@[expose] def specialFibre : pullback f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) ⟶
    Spec (CommRingCat.of ((CompletedBase G p ⧸ Ideal.map (toCompletedBase G p) G.I) ⧸
      Ideal.span {(p.val : CompletedBase G p ⧸ Ideal.map (toCompletedBase G p) G.I)})) :=
  pullback.snd f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))

/-- Affine opens of `X`, pulled back to `X_k`. -/
@[expose] def fibreFamily : AffineOpenIndex X ⥤
    (pullback f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))).Opens :=
  pulledFamily (pullback.fst f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))))

/-- The special fibre of an affine open subset is affine. -/
theorem fibreFamily_affine (U : X.affineOpens) : IsAffine ((fibreFamily p f).obj (affineOpenIndex U)) :=
  have : IsAffineHom (pullback.fst f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback f
      (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))).flip inferInstance
  U.property.preimage (pullback.fst f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))))

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. For an arbitrary smooth `A₀`-scheme `X`,
the cohomology of the base-changed Adams pullback is the derived limit of that of the twists
`U_k^(1)`, with `U` running through the affine open subsets of `X`. -/
def adamsDescent [Smooth f] :
    RGammaDelta (crystallineBP p N) (bc (crystallineProjection p N) (adamsOver p N f)) ≅
      twistedLimit (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
        (specialFibre p f) (fibreFamily p f) :=
  have h : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))) :=
    inferInstance
  (deltaFunctor (crystallineBP p N)).mapIso (adamsTwistIso p N f).symm.op ≪≫
    @twistedDescent p.val _ _ _ _ (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
      _ (specialFibre p f) _ _ (fibreFamily p f) h (pulledFamily_directed _)

/-- The projections of the Adams descent isomorphism are pullbacks through `adamsTwistIso`. -/
theorem adamsDescent_projection [Smooth f] (d : AffineOpenIndex X) :
    (adamsDescent p N f).hom ≫ twistedProjection (crystallineBP p N).obj.prism
        (crystallineBP_isCrystalline p N) (specialFibre p f) (fibreFamily p f) d =
      deltaPullback (crystallineBP p N) (twistedRestriction (crystallineBP p N).obj.prism
        (crystallineBP_isCrystalline p N) (specialFibre p f) ((fibreFamily p f).obj d) ≫
          (adamsTwistIso p N f).inv) := by
  have h : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))) :=
    inferInstance
  have e := @twistedDescent_projection p.val _ _ _ _ (crystallineBP p N).obj.prism
    (crystallineBP_isCrystalline p N) _ (specialFibre p f) _ _ (fibreFamily p f) h
      (pulledFamily_directed _) d
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ?_)
  exact (deltaPullback_comp (crystallineBP p N) _ _).symm

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The Adams identification preserves the projection
to `X`. -/
theorem adamsTwistIso_toScheme (n : ℕ) :
    (adamsTwistIso p N f).hom.app n ≫ toScheme f
        (crysEnd (crystallineBP p N) (crystallineBP_isCrystalline p N))
        (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) n =
      toScheme f (crystallineProjection p N)
        (Spec.map (CommRingCat.ofHom (completedResidue G p))) n :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

end Adams

section AdamsNatural

variable {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} {X X' Y : Scheme.{u}} (f : X ⟶ Y) (a : P ⟶ Q)
  (σ : Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)) ⟶ Y) (j : X' ⟶ X)

/-- The map of base changes induced by a map of schemes, over the new base. -/
@[expose] def fibreMap : Over.mk (pullback.snd (j ≫ f) σ) ⟶ Over.mk (pullback.snd f σ) :=
  Over.homMk (pullback.lift (pullback.fst (j ≫ f) σ ≫ j) (pullback.snd (j ≫ f) σ)
    ((Category.assoc _ _ _).trans pullback.condition)) (pullback.lift_snd _ _ _)

/-- The projection to the original scheme is natural. -/
theorem toScheme_natural (n : ℕ) :
    ((targetFunctor a).map (fibreMap f σ j)).app n ≫ toScheme f a σ n =
      toScheme (j ≫ f) a σ n ≫ j := by
  have e1 := toOriginal_natural a (fibreMap f σ j) n
  have e2 : (fibreMap f σ j).left ≫ pullback.fst f σ = pullback.fst (j ≫ f) σ ≫ j :=
    pullback.lift_fst _ _ _
  have e3 : toScheme f a σ n = toOriginal a (Over.mk (pullback.snd f σ)) n ≫ pullback.fst f σ :=
    (Category.assoc _ _ _).symm
  have e4 : toScheme (j ≫ f) a σ n =
      toOriginal a (Over.mk (pullback.snd (j ≫ f) σ)) n ≫ pullback.fst (j ≫ f) σ :=
    (Category.assoc _ _ _).symm
  rw [e3, e4]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e2).trans (Category.assoc _ _ _).symm)))

/-- Maps into a completed base change are determined by the projection to the scheme. -/
private theorem target_ext {T : PadicFormalTarget Q}
    (F F' : T ⟶ bc a (PadicFormalTarget.ofScheme P (pullback.snd f σ)))
    (hF : ∀ n, F.app n ≫ toScheme f a σ n = F'.app n ≫ toScheme f a σ n) : F = F' :=
  PadicFormalTarget.Hom.ext (funext fun n => (toScheme_cartesian f a σ n).hom_ext (hF n)
    ((F.over n).trans (F'.over n).symm))

private theorem natural_square {C : Type*} [Category* C] {E E' B B' X₀ X₁ : C} {m : E' ⟶ E}
    {i : E ⟶ B} {i' : E' ⟶ B'} {m' : B' ⟶ B} {s : E ⟶ X₀} {t : B ⟶ X₀} {s' : E' ⟶ X₁}
    {t' : B' ⟶ X₁} {k : X₁ ⟶ X₀} (h₁ : i ≫ t = s) (h₂ : i' ≫ t' = s') (h₃ : m ≫ s = s' ≫ k)
    (h₄ : m' ≫ t = t' ≫ k) : (m ≫ i) ≫ t = (i' ≫ m') ≫ t := by
  rw [Category.assoc, h₁, h₃, Category.assoc, h₄, ← Category.assoc, h₂]

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) (h : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- The map of Adams targets induced by a map of schemes. -/
@[expose] def adamsMap : adamsOver p N (j ≫ h) ⟶ adamsOver p N h :=
  (schemeCompletion (completedBP p N)).map
    (fibreMap (P := completedBP p N) h (Spec.map (CommRingCat.ofHom (completedResidue G p))) j)

/-- The map of twisted special fibres induced by a map of schemes. -/
@[expose] def specialTwistMap :
    twistedOver (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
        (pullback.snd (j ≫ h) (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))) ⟶
      twistedOver (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
        (pullback.snd h (Spec.map (CommRingCat.ofHom (ordinaryResidue p G)))) :=
  (targetFunctor (crysEnd (crystallineBP p N) (crystallineBP_isCrystalline p N))).map
    (fibreMap (P := crystallineBP p N) h (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) j)

private theorem adamsMap_toScheme (n : ℕ) :
    (bcMap (crystallineProjection p N) (adamsMap j p N h)).app n ≫
        toScheme h (crystallineProjection p N)
          (Spec.map (CommRingCat.ofHom (completedResidue G p))) n =
      toScheme (j ≫ h) (crystallineProjection p N)
        (Spec.map (CommRingCat.ofHom (completedResidue G p))) n ≫ j :=
  toScheme_natural h (crystallineProjection p N)
    (Spec.map (CommRingCat.ofHom (completedResidue G p))) j n

private theorem specialTwistMap_toScheme (n : ℕ) :
    (specialTwistMap j p N h).app n ≫
        toScheme h (crysEnd (crystallineBP p N) (crystallineBP_isCrystalline p N))
          (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) n =
      toScheme (j ≫ h) (crysEnd (crystallineBP p N) (crystallineBP_isCrystalline p N))
        (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) n ≫ j :=
  toScheme_natural h (crysEnd (crystallineBP p N) (crystallineBP_isCrystalline p N))
    (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) j n

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The Adams identification is natural for maps of
schemes over `A₀`. -/
theorem adamsTwistIso_natural :
    bcMap (crystallineProjection p N) (adamsMap j p N h) ≫ (adamsTwistIso p N h).hom =
      (adamsTwistIso p N (j ≫ h)).hom ≫ specialTwistMap j p N h :=
  target_ext h (crysEnd (crystallineBP p N) (crystallineBP_isCrystalline p N))
    (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) _ _ fun n =>
      natural_square (adamsTwistIso_toScheme p N h n) (adamsTwistIso_toScheme p N (j ≫ h) n)
        (adamsMap_toScheme j p N h n) (specialTwistMap_toScheme j p N h n)

end AdamsNatural

section OpenFibre

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} {X Y : Scheme.{u}} (f : X ⟶ Y)
  (σ : Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)) ⟶ Y) (U : X.Opens)

private theorem openFibre_cartesian :
    IsPullback (pullback.fst f σ ∣_ U) ((pullback.fst f σ ⁻¹ᵁ U).ι ≫ pullback.snd f σ)
      (U.ι ≫ f) σ :=
  (isPullback_morphismRestrict (pullback.fst f σ) U).paste_vert (IsPullback.of_hasPullback f σ)

/-- The inverse image of an open subset in a base change is the base change of the open subset. -/
def openFibreIso : Over.mk ((pullback.fst f σ ⁻¹ᵁ U).ι ≫ pullback.snd f σ) ≅
    Over.mk (pullback.snd (U.ι ≫ f) σ) :=
  Over.isoMk (IsPullback.isoIsPullback _ _ (openFibre_cartesian f σ U)
    (IsPullback.of_hasPullback (U.ι ≫ f) σ)) (IsPullback.isoIsPullback_hom_snd _ _ _ _)

/-- The identification of the two open subschemes is compatible with their inclusions. -/
theorem openFibreIso_inclusion :
    (openFibreIso f σ U).hom ≫ fibreMap f σ U.ι =
      openInclusion (pullback.snd f σ) (pullback.fst f σ ⁻¹ᵁ U) := by
  apply Over.OverMorphism.ext
  have e1 : (openFibreIso f σ U).hom.left ≫ pullback.fst (U.ι ≫ f) σ = pullback.fst f σ ∣_ U :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have e2 : (openFibreIso f σ U).hom.left ≫ pullback.snd (U.ι ≫ f) σ =
      (pullback.fst f σ ⁻¹ᵁ U).ι ≫ pullback.snd f σ :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  have e3 : (fibreMap f σ U.ι).left ≫ pullback.fst f σ = pullback.fst (U.ι ≫ f) σ ≫ U.ι :=
    pullback.lift_fst _ _ _
  have e4 : (fibreMap f σ U.ι).left ≫ pullback.snd f σ = pullback.snd (U.ι ≫ f) σ :=
    pullback.lift_snd _ _ _
  refine pullback.hom_ext (f := f) (g := σ) ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e3).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.ι) e1).trans ?_)
    exact morphismRestrict_ι _ _
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e4).trans e2)

end OpenFibre

section Components

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- The twist of the identification of `h⁻¹(U)` with the special fibre `U_k`. -/
@[expose] def openFibreTwist (U : X.Opens) :
    twistedOver (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
        ((pullback.fst f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) ⁻¹ᵁ U).ι ≫
          specialFibre p f) ⟶
      twistedOver (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
        (specialFibre p (U.ι ≫ f)) :=
  (targetFunctor (crysEnd (crystallineBP p N) (crystallineBP_isCrystalline p N))).map
    (openFibreIso (P := crystallineBP p N) f
      (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) U).hom

instance instIsIsoOpenFibreTwist (U : X.Opens) : IsIso (openFibreTwist p N f U) :=
  Functor.map_isIso _ _

private theorem openFibreTwist_inclusion (U : X.Opens) :
    openFibreTwist p N f U ≫ specialTwistMap U.ι p N f =
      twistedRestriction (crystallineBP p N).obj.prism (crystallineBP_isCrystalline p N)
        (specialFibre p f)
        (pullback.fst f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) ⁻¹ᵁ U) :=
  ((targetFunctor (crysEnd (crystallineBP p N) (crystallineBP_isCrystalline p N))).map_comp
    _ _).symm.trans (congrArg (targetFunctor (crysEnd (crystallineBP p N)
      (crystallineBP_isCrystalline p N))).map (openFibreIso_inclusion (P := crystallineBP p N) f
        (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))) U))

private theorem inverse_square {C : Type*} [Category* C] {W E E' B B' : C} {i : E ≅ B}
    {i' : E' ≅ B'} {m : E' ⟶ E} {m' : B' ⟶ B} {r : W ⟶ B} {o : W ⟶ B'}
    (h₁ : m ≫ i.hom = i'.hom ≫ m') (h₂ : o ≫ m' = r) :
    r ≫ i.inv = (o ≫ i'.inv) ≫ m := by
  rw [Iso.comp_inv_eq, Category.assoc, h₁, Category.assoc, Iso.inv_hom_id_assoc, h₂]

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. The component of the Adams descent
isomorphism at an affine open subset `U` of `X` is restriction to the Adams pullback of `U`,
followed by the identification `adamsTwistIso` for `U`. -/
theorem adamsDescent_component [Smooth f] (U : X.affineOpens) :
    (adamsDescent p N f).hom ≫ twistedProjection (crystallineBP p N).obj.prism
        (crystallineBP_isCrystalline p N) (specialFibre p f) (fibreFamily p f) (affineOpenIndex U) =
      deltaPullback (crystallineBP p N)
          (bcMap (crystallineProjection p N) (adamsMap U.val.ι p N f)) ≫
        deltaPullback (crystallineBP p N) (openFibreTwist p N f U.val ≫
          (adamsTwistIso p N (U.val.ι ≫ f)).inv) := by
  refine (adamsDescent_projection p N f (affineOpenIndex U)).trans ?_
  refine Eq.trans ?_ (deltaPullback_comp (crystallineBP p N) _ _)
  exact congrArg (deltaPullback (crystallineBP p N)) (inverse_square
    (adamsTwistIso_natural U.val.ι p N f) (openFibreTwist_inclusion p N f U.val))

end Components

section Global

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (p : Nat.Primes) [Fact p.val.Prime] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- Paper: Complete Theorem II.3.8.2.1 (clause 7), p. 208. `affinePhiGlobal` is `affinePhi` for the
special fibre, so the recovery statements for `affinePhi` apply to it. -/
theorem affinePhiGlobal_eq_affinePhi [Smooth f] [IsAffine X] :
    let L := Uncompleted.jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    let Q₀ := crystallineBP p N'
    let hc := crystallineBP_isCrystalline p N'
    let g := pullback.snd f' (Spec.map (CommRingCat.ofHom (ordinaryResidue p L.prism)))
    ∀ (hs : Smooth g)
      (ha : IsAffine (pullback f' (Spec.map (CommRingCat.ofHom (ordinaryResidue p L.prism))))),
      (affinePhiGlobal N p f).hom = (@affinePhi p _ _ _ _ Q₀.obj.prism _ g hc hs ha).hom := by
  intro L N' f' Q₀ hc g hs ha
  have hunit := delta_unit_iso Q₀ hc (twistedOver Q₀.obj.prism hc g)
  exact (cancel_mono ((completeUnit Q₀).app (RGammaDelta Q₀ (twistedOver Q₀.obj.prism hc g)))).mp
    ((affinePhiGlobal_eq N p f).trans (@affinePhi_eq p _ _ _ _ Q₀.obj.prism _ g hc hs ha).symm)

end Global

end Masullo.ADIV.PrimeComparison.Prismatic

end
end
