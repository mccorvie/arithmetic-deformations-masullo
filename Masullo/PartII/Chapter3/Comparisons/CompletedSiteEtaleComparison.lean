module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison_Universal
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise

/-!
# The second comparison after completion at `(p, I)`

Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). For a normalized global prism,
`X` smooth over `A₀`, a prime `p` and either choice of the algebra of fractions, we construct over
the original base `A` the arrows

`LΛ_(p,I) C_A^et(X) ← LΛ_(p,I) C_A^fac(X) → K_p(X)|_A ← RΓ_Δ(X_p^(1)/B)|_A`.

The first is `factorialEtaleIso`, the second is `completedSiteIso` and the third is the primewise
comparison `canonicalAlpha`, which is equal to `adamsAlpha`. All are isomorphisms. The composite
`etaleComparison` is the only map whose restriction to the cohomology of the uncompleted site is the
joint completion of strings of charts.

Scope: the underlying objects of the derived categories of modules. Prismatic cohomology lives one
universe above the scheme, so the comparison is stated after the fully faithful functor `raise`.
Nothing is asserted here about multiplicative structures, or about maps of schemes which are not
étale.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion StringCobar
open Masullo.ADIV.PrimeComparison.Prismatic PrimewiseComparisonUncompleted
open PrimewiseComparisonUncompleted.AdamsPullback
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Categories

variable {C D : Type*} [Category* C] [Category* D]

private theorem map_then {P : C ⥤ D} {X Y Z : C} {W : D} {i : X ⟶ Y} {e : Y ⟶ Z} {a : X ⟶ Z}
    (h : i ≫ e = a) (t : P.obj Z ⟶ W) : P.map i ≫ P.map e ≫ t = P.map a ≫ t := by
  rw [← h, P.map_comp, Category.assoc]

private theorem restrict_follow (V : D ⥤ C) {P Y : C} {K L : D} {i : P ⟶ Y} {c : Y ⟶ V.obj K}
    {x : P ⟶ V.obj K} (h : i ≫ c = x) (e : K ⟶ L) :
    i ≫ c ≫ V.map e = x ≫ V.map e := by
  rw [← Category.assoc, h]

private theorem paste {X Y Z X' Y' Z' : C} {a : X ⟶ Y} {c : Y ⟶ Z} {a' : X' ⟶ Y'} {c' : Y' ⟶ Z'}
    {r : X ⟶ X'} {s : Y ⟶ Y'} {t : Z ⟶ Z'} (h : a ≫ s = r ≫ a') (h' : c ≫ t = s ≫ c') :
    (a ≫ c) ≫ t = r ≫ a' ≫ c' := by
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

private theorem inverse_square {X Y X' Y' : C} (a : X ≅ Y) (a' : X' ≅ Y') {r : X ⟶ X'}
    {s : Y ⟶ Y'} (h : a.hom ≫ s = r ≫ a'.hom) : a.inv ≫ r = s ≫ a'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem map_square (P : C ⥤ D) {X Y X' Y' : C} {a : X ⟶ Y} {a' : X' ⟶ Y'} {r : X ⟶ X'}
    {s : Y ⟶ Y'} (h : a ≫ s = r ≫ a') : P.map a ≫ P.map s = P.map r ≫ P.map a' := by
  rw [← P.map_comp, h, P.map_comp]


private theorem hom_ext_of_unit (P : C ⥤ D) [P.Full] [P.Faithful] {S X Y : C} {Z : D} {i : S ⟶ X}
    (hi : Function.Injective fun q : X ⟶ Y => i ≫ q) (e : P.obj Y ≅ Z) {t t' : P.obj X ⟶ Z}
    (h : P.map i ≫ t = P.map i ≫ t') : t = t' := by
  rw [← cancel_mono e.inv]
  obtain ⟨g, hg⟩ := P.map_surjective (t ≫ e.inv)
  obtain ⟨g', hg'⟩ := P.map_surjective (t' ≫ e.inv)
  have h₀ : g = g' := hi (P.map_injective (by
    rw [P.map_comp, P.map_comp, hg, hg', ← Category.assoc, h, Category.assoc]))
  rw [← hg, ← hg', h₀]

private theorem cancel_follow {X Y Z : C} {i : X ⟶ Y} {W : C} {t t' : Y ⟶ Z} {e : Z ⟶ W}
    {m : X ⟶ W} (he : IsIso e) (h : i ≫ t ≫ e = m) (h' : i ≫ t' ≫ e = m) : i ≫ t = i ≫ t' := by
  rw [← cancel_mono e, Category.assoc, h, Category.assoc, h']

end Categories

section Site

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)

local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "V" => restrictAdicRaised G
local notation "S(" f ")" => Functor.obj DerivedCategory.Plus.ι (siteCohomology f N k)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The identification
`LΛ_(p,I) C_A^fac(X) ≅ K_p(X)|_A` in the universe of the test category. -/
@[expose] def raisedSiteIso [Smooth f] :
    (raise A).obj ((completeAtPrime G p).obj (siteCohomology f N k)) ≅
      (V).obj ((raise Â).obj (Kp f N k p)) :=
  (raise A).mapIso (completedSiteIso f N k p) ≪≫
    (restrictRaise (algebraMap A Â)).app (Kp f N k p)

/-- The raised identification extends the map `siteToKp` of the primewise comparison. -/
theorem raisedSiteIso_unit [Smooth f] :
    (raise A).map ((primeCompletionUnitO G p).app S(f)) ≫ (raisedSiteIso f N k p).hom =
      siteToKp f N k p :=
  map_then (completedSiteIso_unit f N k p) _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). The raised identification restricts to the
unit of the extension of scalars `A → Â` followed by the universal map `siteCompletion` over `Â`. -/
theorem raisedSiteIso_scalar [Smooth f] :
    (raise A).map ((primeCompletionUnitO G p).app S(f)) ≫ (raisedSiteIso f N k p).hom =
      scalarUnit f N k ≫ (V).map (PrimewiseComparisonUncompleted.siteCompletion f N k p) :=
  (raisedSiteIso_unit f N k p).trans (siteToKp_eq f N k p)

/-- The raised identification commutes with étale restriction. -/
theorem raisedSiteIso_restrict [Smooth f] :
    (raisedSiteIso f N k p).hom ≫ (V).map ((raise Â).map (KpRestriction π f N k p)) =
      (raise A).map ((completeAtPrime G p).map (siteRestriction π f N k)) ≫
        (raisedSiteIso (π ≫ f) N k p).hom :=
  paste (map_square (raise A) (completedSiteIso_restrict π f N k p))
    ((restrictRaise (algebraMap A Â)).hom.naturality (KpRestriction π f N k p)).symm

end Site

section Comparison

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime]
  (J : JointCompletion N)

local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "V" => restrictAdicRaised G
local notation "S(" f ")" => Functor.obj DerivedCategory.Plus.ι (siteCohomology f N k)
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "Δ(" f ")" => RGammaDelta (completedBP p (JointCompletion.normalization J))
  (adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J f))
local notation "d" => deltaPullback (completedBP p (JointCompletion.normalization J))
  (overMap π f N p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). The comparison
`LΛ_(p,I) C_A^fac(X) ≃ RΓ_Δ(X_p^(1)/B)` over the original base. -/
@[expose] def siteComparison [Smooth f] :
    (raise A).obj ((completeAtPrime G p).obj (siteCohomology f N k)) ≅
      (V).obj ((Rs).obj Δ(f)) :=
  raisedSiteIso f N k p ≪≫ (V).mapIso (canonicalAlpha f N k p J).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10), second equivalence. The
comparison `LΛ_(p,I) C_A^et(X) ≃ RΓ_Δ(X_p^(1)/B)` over the original base: the inverse of the
first equivalence, the identification with `K_p(X)` and the inverse of the primewise comparison. -/
@[expose] def etaleComparison [Smooth f] :
    (raise A).obj ((completeAtPrime G p).obj (etaleCohomology f N k)) ≅
      (V).obj ((Rs).obj Δ(f)) :=
  (raise A).mapIso (factorialEtaleIso f N k p).symm ≪≫ siteComparison f N k p J

/-- The second equivalence after the first one is the comparison of the factorial site. -/
theorem etaleComparison_factorial [Smooth f] :
    (raise A).map (factorialEtaleIso f N k p).hom ≫ (etaleComparison f N k p J).hom =
      (siteComparison f N k p J).hom :=
  ((raise A).mapIso (factorialEtaleIso f N k p)).hom_inv_id_assoc _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Followed by the primewise comparison of Theorem
II.3.7.1.2, the comparison of the factorial site is the identification with `K_p(X)`. -/
theorem siteComparison_alpha [Smooth f] :
    (siteComparison f N k p J).hom ≫ (V).map (adamsAlpha f N k p J).hom =
      (raisedSiteIso f N k p).hom := by
  rw [adamsAlpha_eq_canonical]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((V).mapIso (canonicalAlpha f N k p J)).inv_hom_id).trans (Category.comp_id _))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Followed by the primewise comparison, the second
equivalence is the inverse of the first one and the identification with `K_p(X)`. -/
theorem etaleComparison_alpha [Smooth f] :
    (etaleComparison f N k p J).hom ≫ (V).map (adamsAlpha f N k p J).hom =
      (raise A).map (factorialEtaleIso f N k p).inv ≫ (raisedSiteIso f N k p).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparison_alpha f N k p J))

/-- Over `B` the primewise comparison is the evaluation on marked charts, followed by the canonical
identification of `K_p(X)` with the marked cochains `KpB`. -/
theorem alpha_marked [Smooth f] :
    (adamsAlpha f N k p J).hom ≫ (canonicalUnderlying f N k p J).hom =
      (Rs).map (adamsAlphaB f N k p J).hom := by
  rw [adamsAlpha_eq_canonical]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (canonicalUnderlying f N k p J).inv_hom_id).trans (Category.comp_id _))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On the cohomology of the uncompleted site the
comparison with prismatic cohomology, evaluated on marked charts, is the joint completion at the last
vertex of every string of charts. -/
theorem siteComparison_charts [Smooth f] :
    (raise A).map ((primeCompletionUnitO G p).app S(f)) ≫ (siteComparison f N k p J).hom ≫
        (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom := by
  have h₁ : (siteComparison f N k p J).hom ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (raisedSiteIso f N k p).hom ≫ (V).map (canonicalUnderlying f N k p J).hom := by
    rw [← alpha_marked, Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (siteComparison_alpha f N k p J))
  refine (congrArg (_ ≫ ·) h₁).trans ((restrict_follow (V) (raisedSiteIso_unit f N k p) _).trans ?_)
  exact (eq_canonicalUnderlying_iff f N k p J _).mp rfl

/-- The unit of the étale side, restricted to the factorial site. -/
theorem etale_unit [Smooth f] :
    DerivedCategory.Plus.ι.map (facToEt f N k) ≫
        (primeCompletionUnitO G p).app (DerivedCategory.Plus.ι.obj (etaleCohomology f N k)) =
      (primeCompletionUnitO G p).app S(f) ≫ (factorialEtaleIso f N k p).hom :=
  (primeCompletionUnitO G p).naturality (DerivedCategory.Plus.ι.map (facToEt f N k))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence, restricted along
`C_A^fac(X) → C_A^et(X) → LΛ_(p,I) C_A^et(X)` and evaluated on marked charts, is the joint completion
at the last vertex of every string of charts. -/
theorem etaleComparison_charts [Smooth f] :
    (raise A).map (DerivedCategory.Plus.ι.map (facToEt f N k) ≫
        (primeCompletionUnitO G p).app (DerivedCategory.Plus.ι.obj (etaleCohomology f N k))) ≫
      (etaleComparison f N k p J).hom ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom := by
  have h := (Category.assoc ((raise A).map (factorialEtaleIso f N k p).hom) _
    ((V).map ((Rs).map (adamsAlphaB f N k p J).hom))).symm.trans
      (congrArg (· ≫ _) (etaleComparison_factorial f N k p J))
  exact (map_then (etale_unit f N k p).symm _).symm.trans ((congrArg (_ ≫ ·) h).trans
    (siteComparison_charts f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparison of the factorial site does not depend
on the joint completion of the base. -/
theorem siteComparison_joint [Smooth f] (J₁ : JointCompletion N) :
    (siteComparison f N k p J).hom ≫ (V).map (eqToHom (source_eq f p J J₁)) =
      (siteComparison f N k p J₁).hom := by
  obtain rfl := jointCompletion_unique J J₁
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence does not depend on the joint
completion of the base. -/
theorem etaleComparison_joint [Smooth f] (J₁ : JointCompletion N) :
    (etaleComparison f N k p J).hom ≫ (V).map (eqToHom (source_eq f p J J₁)) =
      (etaleComparison f N k p J₁).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparison_joint f N k p J J₁))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparison of the factorial site commutes with
étale restriction and the geometric pullback of prismatic cohomology. -/
theorem siteComparison_restrict [Smooth f] :
    (siteComparison f N k p J).hom ≫ (V).map ((Rs).map d) =
      (raise A).map ((completeAtPrime G p).map (siteRestriction π f N k)) ≫
        (siteComparison (π ≫ f) N k p J).hom :=
  paste (raisedSiteIso_restrict π f N k p) (map_square (V)
    (inverse_square (canonicalAlpha f N k p J) (canonicalAlpha (π ≫ f) N k p J)
      (canonicalAlpha_restrict π f N k p J)))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence commutes with restriction to
étale schemes: with `etaleRestriction` on the étale cohomology and the geometric pullback on
prismatic cohomology. -/
theorem etaleComparison_restrict [Smooth f] :
    (etaleComparison f N k p J).hom ≫ (V).map ((Rs).map d) =
      (raise A).map ((completeAtPrime G p).map (etaleRestriction π f N k)) ≫
        (etaleComparison (π ≫ f) N k p J).hom :=
  paste (map_square (raise A) (inverse_square (factorialEtaleIso f N k p)
    (factorialEtaleIso (π ≫ f) N k p) (factorialEtaleIso_restrict π f N k p)))
    (siteComparison_restrict π f N k p J)

/-- Maps from the raised completion of `C_A^fac(X)` to prismatic cohomology are determined on
`C_A^fac(X)`. -/
theorem prismatic_hom_ext [Smooth f]
    {t t' : (raise A).obj ((completeAtPrime G p).obj (siteCohomology f N k)) ⟶
      (V).obj ((Rs).obj Δ(f))}
    (h : (raise A).map ((primeCompletionUnitO G p).app S(f)) ≫ t =
      (raise A).map ((primeCompletionUnitO G p).app S(f)) ≫ t') : t = t' := by
  have := SmallModel.raise_full (R := A)
  have := SmallModel.raise_faithful (R := A)
  exact hom_ext_of_unit (raise A) ((completion_reflection (Ideal.span {(p.val : A)} ⊔ G.I)
    ((Submodule.fg_span_singleton _).sup (prismFg_I G)) S(f)).2 _
      (restricted_complete f N k p)).injective
    ((restrictRaise (algebraMap A Â)).app (Kp f N k p) ≪≫
      (V).mapIso (canonicalAlpha f N k p J).symm) h

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparison of the factorial site is the only map
which on the uncompleted site is the joint completion of strings of charts. -/
theorem siteComparison_hom_unique [Smooth f]
    (t : (raise A).obj ((completeAtPrime G p).obj (siteCohomology f N k)) ⟶
      (V).obj ((Rs).obj Δ(f)))
    (ht : (raise A).map ((primeCompletionUnitO G p).app S(f)) ≫ t ≫
        (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom) :
    t = (siteComparison f N k p J).hom :=
  prismatic_hom_ext f N k p J (cancel_follow
    (((V).mapIso ((Rs).mapIso (adamsAlphaB f N k p J))).isIso_hom) ht
    (siteComparison_charts f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence is the only map which,
restricted along `C_A^fac(X) → C_A^et(X) → LΛ_(p,I) C_A^et(X)`, is the joint completion of strings of
charts. -/
theorem etaleComparison_hom_unique [Smooth f]
    (t : (raise A).obj ((completeAtPrime G p).obj (etaleCohomology f N k)) ⟶
      (V).obj ((Rs).obj Δ(f)))
    (ht : (raise A).map (DerivedCategory.Plus.ι.map (facToEt f N k) ≫
        (primeCompletionUnitO G p).app (DerivedCategory.Plus.ι.obj (etaleCohomology f N k))) ≫ t ≫
          (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom) :
    t = (etaleComparison f N k p J).hom := by
  have h := siteComparison_hom_unique f N k p J
    ((raise A).map (factorialEtaleIso f N k p).hom ≫ t)
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((map_then (etale_unit f N k p).symm _).trans ht))
  exact ((Iso.eq_inv_comp ((raise A).mapIso (factorialEtaleIso f N k p))).mpr h)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, with Definition II.1.3.1.1. For the two choices of the
algebra of fractions, the comparisons with the same prismatic cohomology correspond under the
canonical identification `fractionChange` of the complexes `K_p(X)`. -/
theorem siteComparison_fractions [Smooth f] (k₁ k₂ : AllOrders.Choice) :
    (siteComparison f N k₁ p J).hom ≫ (V).map (canonicalAlpha f N k₂ p J).hom =
      (raisedSiteIso f N k₁ p).hom ≫ (V).map (fractionChange f N p J k₁ k₂).hom := by
  have h : (canonicalAlpha f N k₁ p J).inv ≫ (canonicalAlpha f N k₂ p J).hom =
      (fractionChange f N p J k₁ k₂).hom :=
    (Iso.inv_comp_eq _).mpr
      (congrArg Iso.hom (canonicalAlpha_fractionChange f N p J k₁ k₂)).symm
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (((V).map_comp _ _).symm.trans (congrArg (V).map h)))

end Comparison

end Masullo.ADIV.CompletedEtaleComparison
