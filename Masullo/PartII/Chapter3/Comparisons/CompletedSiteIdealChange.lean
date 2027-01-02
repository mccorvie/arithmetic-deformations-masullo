module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteIdealChange_Completion
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise

/-!
# The comparison after completion at `(p, J_p)`

Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence: the ideal `(p, I)` in Equation
(II.3.7.1.10) may be replaced by `(p, J_p)`. For a normalized global prism, `X` smooth over `A₀`, a
prime `p` and either choice of the algebra of fractions, we construct over the original base `A`

`LΛ_(p,J_p) C_A^et(X) ← LΛ_(p,J_p) C_A^fac(X) → RΓ_Δ(X_p^(1)/B)|_A`.

The first arrow is the completion of the map `facToEt` at the new ideal. The second is the only map
which on the cohomology of the uncompleted site is the joint completion of strings of charts. The
canonical isomorphism `LΛ_(p,I) ≅ LΛ_(p,J_p)`, which is determined by the two units, carries the
comparisons at `(p, I)` to those at `(p, J_p)`. The squares for étale restriction follow.

Scope: as for the comparison at `(p, I)`, the statements concern the underlying objects of the
derived categories of modules, after the fully faithful functor `raise`. Nothing is asserted here
about multiplicative structures. The base is not assumed `I`-complete or `I`-crystalline.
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

private theorem map_then (P : C ⥤ D) {X Y Z : C} {W : D} {i : X ⟶ Y} {e : Y ⟶ Z} {a : X ⟶ Z}
    (h : i ≫ e = a) (t : P.obj Z ⟶ W) : P.map i ≫ P.map e ≫ t = P.map a ≫ t := by
  rw [← h, P.map_comp, Category.assoc]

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

private theorem cancel_change {W X Y Z : C} (e : X ≅ Y) {i : W ⟶ X} {j : W ⟶ Y} {t : Y ⟶ Z}
    {s : X ⟶ Z} {m : W ⟶ Z} (hj : i ≫ e.hom = j) (hs : ∀ q : X ⟶ Z, i ≫ q = m → q = s)
    (ht : j ≫ t = m) : t = e.inv ≫ s :=
  (Iso.eq_inv_comp e).mpr (hs _ (by rw [← Category.assoc, hj, ht]))

end Categories

section Completion

variable {A : Type u} [CommRing A] (G : AllOrders.Prism A) (p : Nat.Primes)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The functor `LΛ_(p,J_p)` on bounded below complexes
of `A`-modules, with values in `D(A)`. -/
@[expose] def completeAtCartier :
    DerivedCategory.Plus (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  DerivedCategory.Plus.ι ⋙ cartierCompletionO G p

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The canonical isomorphism `LΛ_(p,I) ≅ LΛ_(p,J_p)` on
bounded below complexes. -/
@[expose] def completeAtChange : completeAtPrime G p ≅ completeAtCartier G p :=
  Functor.isoWhiskerLeft DerivedCategory.Plus.ι (cartierChange G p)

/-- The canonical isomorphism carries the unit of `LΛ_(p,I)` to the unit of `LΛ_(p,J_p)`. -/
theorem completeAtChange_unit (K : DerivedCategory.Plus (ModuleCat.{u} A)) :
    (primeCompletionUnitO G p).app (DerivedCategory.Plus.ι.obj K) ≫
        (completeAtChange G p).hom.app K =
      (cartierCompletionUnitO G p).app (DerivedCategory.Plus.ι.obj K) :=
  congrArg (fun t => t.app (DerivedCategory.Plus.ι.obj K)) (cartierChange_unit G p)

/-- The canonical isomorphism is the only map which carries one unit to the other. -/
theorem completeAtChange_hom_unique (K : DerivedCategory.Plus (ModuleCat.{u} A))
    (t : (completeAtPrime G p).obj K ⟶ (completeAtCartier G p).obj K)
    (ht : (primeCompletionUnitO G p).app (DerivedCategory.Plus.ι.obj K) ≫ t =
      (cartierCompletionUnitO G p).app (DerivedCategory.Plus.ι.obj K)) :
    t = (completeAtChange G p).hom.app K :=
  cartierChange_hom_unique G p (DerivedCategory.Plus.ι.obj K) t ht

end Completion

section Site

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)

local notation "S(" f ")" => Functor.obj DerivedCategory.Plus.ι (siteCohomology f N k)
local notation "V₀" => restrictAdic G

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map `C_A^fac(X) → C_A^et(X)` becomes an
isomorphism after derived completion at `(p, J_p)`. -/
theorem completeAtCartier_facToEt_isIso [Smooth f] :
    IsIso ((completeAtCartier G p).map (facToEt f N k)) :=
  (NatIso.isIso_map_iff (completeAtChange G p) (facToEt f N k)).mp
    (completeAtPrime_facToEt_isIso f N k p)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The first equivalence of (II.3.7.1.10) for the ideal
`(p, J_p)`: the derived `(p, J_p)`-completion of `facToEt`. -/
@[expose] def factorialEtaleCartierIso [Smooth f] :
    (completeAtCartier G p).obj (siteCohomology f N k) ≅
      (completeAtCartier G p).obj (etaleCohomology f N k) :=
  haveI := completeAtCartier_facToEt_isIso f N k p
  asIso ((completeAtCartier G p).map (facToEt f N k))

/-- The first equivalence for `(p, J_p)` is the completion of `facToEt`. -/
theorem factorialEtaleCartierIso_hom [Smooth f] :
    (factorialEtaleCartierIso f N k p).hom = (completeAtCartier G p).map (facToEt f N k) := by
  rfl

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence, for the first equivalence. The change
of ideal carries the equivalence at `(p, I)` to the equivalence at `(p, J_p)`. -/
theorem factorialEtaleIso_change [Smooth f] :
    (factorialEtaleIso f N k p).hom ≫ (completeAtChange G p).hom.app (etaleCohomology f N k) =
      (completeAtChange G p).hom.app (siteCohomology f N k) ≫
        (factorialEtaleCartierIso f N k p).hom :=
  (completeAtChange G p).hom.naturality (facToEt f N k)

/-- The first equivalence for `(p, J_p)` commutes with étale restriction. -/
theorem factorialEtaleCartierIso_restrict [Smooth f] :
    (factorialEtaleCartierIso f N k p).hom ≫
        (completeAtCartier G p).map (etaleRestriction π f N k) =
      (completeAtCartier G p).map (siteRestriction π f N k) ≫
        (factorialEtaleCartierIso (π ≫ f) N k p).hom :=
  map_square (completeAtCartier G p) (facToEt_restrict π f N k)

/-- The unit of the étale side for `(p, J_p)`, restricted to the factorial site. -/
theorem etale_cartier_unit [Smooth f] :
    DerivedCategory.Plus.ι.map (facToEt f N k) ≫
        (cartierCompletionUnitO G p).app (DerivedCategory.Plus.ι.obj (etaleCohomology f N k)) =
      (cartierCompletionUnitO G p).app S(f) ≫ (factorialEtaleCartierIso f N k p).hom :=
  (cartierCompletionUnitO G p).naturality (DerivedCategory.Plus.ι.map (facToEt f N k))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). The restriction of `K_p(X)` to the original
base is derived complete at `(p, J_p)`. -/
theorem restricted_complete_cartier [Smooth f] :
    _root_.IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.J p.val) ((V₀).obj (Kp f N k p)) :=
  (prime_complete_iff G p _).mp (restricted_complete f N k p)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The original unit to `K_p(X)|_A` is universal among
the maps to derived `(p, J_p)`-complete complexes over `A`. -/
theorem siteUnit_universal_cartier [Smooth f] {E : DerivedCategory (ModuleCat.{u} A)}
    (hE : _root_.IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.J p.val) E) :
    Function.Bijective fun q : (V₀).obj (Kp f N k p) ⟶ E => siteUnit f N k p ≫ q :=
  siteUnit_universal f N k p ((prime_complete_iff G p E).mpr hE)

/-- There is exactly one isomorphism `LΛ_(p,J_p) C_A^fac(X) ≅ K_p(X)|_A` over the original base
which extends the original unit. -/
theorem existsUnique_completedSiteCartierIso [Smooth f] :
    ∃! e : (completeAtCartier G p).obj (siteCohomology f N k) ≅ (V₀).obj (Kp f N k p),
      (cartierCompletionUnitO G p).app S(f) ≫ e.hom = siteUnit f N k p :=
  existsUnique_iso_of_universal
    (_root_.IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.J p.val))
    (cartier_reflection G p S(f)).1 (restricted_complete_cartier f N k p)
    (cartier_reflection G p S(f)).2 (fun _ hE => siteUnit_universal_cartier f N k p hE)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The identification
`LΛ_(p,J_p) C_A^fac(X) ≅ K_p(X)|_A` over the original base, constructed from the unit of the
completion at `(p, J_p)`. -/
def completedSiteCartierIso [Smooth f] :
    (completeAtCartier G p).obj (siteCohomology f N k) ≅ (V₀).obj (Kp f N k p) :=
  (existsUnique_completedSiteCartierIso f N k p).choose

/-- The identification for `(p, J_p)` extends the original unit. -/
theorem completedSiteCartierIso_unit [Smooth f] :
    (cartierCompletionUnitO G p).app S(f) ≫ (completedSiteCartierIso f N k p).hom =
      siteUnit f N k p :=
  (existsUnique_completedSiteCartierIso f N k p).choose_spec.1

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The change of ideal followed by the
identification for `(p, J_p)` is the identification for `(p, I)`. -/
theorem completedSiteIso_change [Smooth f] :
    (completeAtChange G p).hom.app (siteCohomology f N k) ≫ (completedSiteCartierIso f N k p).hom =
      (completedSiteIso f N k p).hom :=
  completedSiteIso_hom_unique f N k p _ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (completedSiteCartierIso f N k p).hom)
      (completeAtChange_unit G p (siteCohomology f N k))).trans
        (completedSiteCartierIso_unit f N k p)))

end Site

section Comparison

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime]
  (J : JointCompletion N)

local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "V" => restrictAdicRaised G
local notation "S(" f ")" => Functor.obj DerivedCategory.Plus.ι (siteCohomology f N k)
local notation "E(" f ")" => Functor.obj DerivedCategory.Plus.ι (etaleCohomology f N k)
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "Δ(" f ")" => RGammaDelta (completedBP p (JointCompletion.normalization J))
  (adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J f))
local notation "d" => deltaPullback (completedBP p (JointCompletion.normalization J))
  (overMap π f N p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The comparison
`LΛ_(p,J_p) C_A^fac(X) ≃ RΓ_Δ(X_p^(1)/B)` over the original base: the identification with `K_p(X)`
given by the unit of the completion at `(p, J_p)`, then the inverse of the primewise comparison. -/
@[expose] def siteComparisonCartier [Smooth f] :
    (raise A).obj ((completeAtCartier G p).obj (siteCohomology f N k)) ≅
      (V).obj ((Rs).obj Δ(f)) :=
  ((raise A).mapIso (completedSiteCartierIso f N k p) ≪≫
    (restrictRaise (algebraMap A Â)).app (Kp f N k p)) ≪≫
      (V).mapIso (canonicalAlpha f N k p J).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The comparison `LΛ_(p,J_p) C_A^et(X)
≃ RΓ_Δ(X_p^(1)/B)` over the original base: the inverse of the first equivalence for `(p, J_p)`
followed by the comparison of the factorial site. -/
@[expose] def etaleComparisonCartier [Smooth f] :
    (raise A).obj ((completeAtCartier G p).obj (etaleCohomology f N k)) ≅
      (V).obj ((Rs).obj Δ(f)) :=
  (raise A).mapIso (factorialEtaleCartierIso f N k p).symm ≪≫ siteComparisonCartier f N k p J

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence, for the factorial site. The change of
ideal followed by the comparison for `(p, J_p)` is the comparison for `(p, I)`. -/
theorem siteComparison_change [Smooth f] :
    (raise A).map ((completeAtChange G p).hom.app (siteCohomology f N k)) ≫
        (siteComparisonCartier f N k p J).hom = (siteComparison f N k p J).hom := by
  have h := map_then (raise A) (completedSiteIso_change f N k p)
    ((restrictRaise (algebraMap A Â)).hom.app (Kp f N k p))
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (V).map (canonicalAlpha f N k p J).inv) h)

/-- The second equivalence for `(p, J_p)` after the first one is the comparison of the factorial
site. -/
theorem etaleComparisonCartier_factorial [Smooth f] :
    (raise A).map (factorialEtaleCartierIso f N k p).hom ≫ (etaleComparisonCartier f N k p J).hom =
      (siteComparisonCartier f N k p J).hom :=
  ((raise A).mapIso (factorialEtaleCartierIso f N k p)).hom_inv_id_assoc _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence, for the étale cohomology. The change
of ideal followed by the comparison for `(p, J_p)` is the comparison for `(p, I)`. -/
theorem etaleComparison_change [Smooth f] :
    (raise A).map ((completeAtChange G p).hom.app (etaleCohomology f N k)) ≫
        (etaleComparisonCartier f N k p J).hom = (etaleComparison f N k p J).hom := by
  have h := map_square (raise A) (inverse_square (factorialEtaleIso f N k p)
    (factorialEtaleCartierIso f N k p) (factorialEtaleIso_change f N k p))
  have h₁ := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (siteComparisonCartier f N k p J).hom) h.symm).trans (Category.assoc _ _ _))
  exact h₁.trans (congrArg (_ ≫ ·) (siteComparison_change f N k p J))

/-- The comparison of the factorial site for `(p, J_p)` is obtained from the one for `(p, I)` by the
inverse change of ideal. -/
theorem siteComparisonCartier_eq [Smooth f] :
    siteComparisonCartier f N k p J =
      (raise A).mapIso ((completeAtChange G p).symm.app (siteCohomology f N k)) ≪≫
        siteComparison f N k p J :=
  Iso.ext ((Iso.eq_inv_comp ((raise A).mapIso
    ((completeAtChange G p).app (siteCohomology f N k)))).mpr (siteComparison_change f N k p J))

/-- The comparison of the étale cohomology for `(p, J_p)` is obtained from the one for `(p, I)` by
the inverse change of ideal. -/
theorem etaleComparisonCartier_eq [Smooth f] :
    etaleComparisonCartier f N k p J =
      (raise A).mapIso ((completeAtChange G p).symm.app (etaleCohomology f N k)) ≪≫
        etaleComparison f N k p J :=
  Iso.ext ((Iso.eq_inv_comp ((raise A).mapIso
    ((completeAtChange G p).app (etaleCohomology f N k)))).mpr (etaleComparison_change f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On the cohomology of the uncompleted site the
comparison for `(p, J_p)`, evaluated on marked charts, is the joint completion at the last vertex of
every string of charts. -/
theorem siteComparisonCartier_charts [Smooth f] :
    (raise A).map ((cartierCompletionUnitO G p).app S(f)) ≫
        (siteComparisonCartier f N k p J).hom ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom := by
  have h := (Category.assoc _ _ _).symm.trans (congrArg
    (· ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom)) (siteComparison_change f N k p J))
  exact (map_then (raise A) (completeAtChange_unit G p (siteCohomology f N k)) _).symm.trans
    ((congrArg (_ ≫ ·) h).trans (siteComparison_charts f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence for `(p, J_p)`, restricted
along `C_A^fac(X) → C_A^et(X) → LΛ_(p,J_p) C_A^et(X)` and evaluated on marked charts, is the joint
completion at the last vertex of every string of charts. -/
theorem etaleComparisonCartier_charts [Smooth f] :
    (raise A).map (DerivedCategory.Plus.ι.map (facToEt f N k) ≫
        (cartierCompletionUnitO G p).app E(f)) ≫
      (etaleComparisonCartier f N k p J).hom ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom := by
  have h := (Category.assoc _ _ _).symm.trans (congrArg
    (· ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom))
      (etaleComparisonCartier_factorial f N k p J))
  exact (map_then (raise A) (etale_cartier_unit f N k p).symm _).symm.trans
    ((congrArg (_ ≫ ·) h).trans (siteComparisonCartier_charts f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparison of the factorial site for `(p, J_p)`
is the only map which on the uncompleted site is the joint completion of strings of charts. In
particular it does not depend on the comparison for `(p, I)`. -/
theorem siteComparisonCartier_hom_unique [Smooth f]
    (t : (raise A).obj ((completeAtCartier G p).obj (siteCohomology f N k)) ⟶
      (V).obj ((Rs).obj Δ(f)))
    (ht : (raise A).map ((cartierCompletionUnitO G p).app S(f)) ≫ t ≫
        (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom) :
    t = (siteComparisonCartier f N k p J).hom := by
  have h := siteComparison_hom_unique f N k p J
    ((raise A).map ((completeAtChange G p).hom.app (siteCohomology f N k)) ≫ t)
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((map_then (raise A) (completeAtChange_unit G p (siteCohomology f N k)) _).trans ht))
  exact (cancel_epi ((raise A).mapIso
    ((completeAtChange G p).app (siteCohomology f N k))).hom).mp
      (h.trans (siteComparison_change f N k p J).symm)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence for `(p, J_p)` is the only
map which, restricted along `C_A^fac(X) → C_A^et(X) → LΛ_(p,J_p) C_A^et(X)`, is the joint completion
of strings of charts. -/
theorem etaleComparisonCartier_hom_unique [Smooth f]
    (t : (raise A).obj ((completeAtCartier G p).obj (etaleCohomology f N k)) ⟶
      (V).obj ((Rs).obj Δ(f)))
    (ht : (raise A).map (DerivedCategory.Plus.ι.map (facToEt f N k) ≫
        (cartierCompletionUnitO G p).app E(f)) ≫ t ≫
          (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom) :
    t = (etaleComparisonCartier f N k p J).hom := by
  have h := siteComparisonCartier_hom_unique f N k p J
    ((raise A).map (factorialEtaleCartierIso f N k p).hom ≫ t)
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((map_then (raise A) (etale_cartier_unit f N k p).symm _).trans ht))
  exact (Iso.eq_inv_comp ((raise A).mapIso (factorialEtaleCartierIso f N k p))).mpr h

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Followed by the primewise comparison of Theorem
II.3.7.1.2, the comparison for `(p, J_p)` is the identification with `K_p(X)`. -/
theorem siteComparisonCartier_alpha [Smooth f] :
    (siteComparisonCartier f N k p J).hom ≫ (V).map (adamsAlpha f N k p J).hom =
      (raise A).map (completedSiteCartierIso f N k p).hom ≫
        (restrictRaise (algebraMap A Â)).hom.app (Kp f N k p) := by
  rw [adamsAlpha_eq_canonical]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((V).mapIso (canonicalAlpha f N k p J)).inv_hom_id).trans (Category.comp_id _))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Followed by the primewise comparison, the second
equivalence for `(p, J_p)` is the inverse of the first one and the identification with `K_p(X)`. -/
theorem etaleComparisonCartier_alpha [Smooth f] :
    (etaleComparisonCartier f N k p J).hom ≫ (V).map (adamsAlpha f N k p J).hom =
      (raise A).map (factorialEtaleCartierIso f N k p).inv ≫
        (raise A).map (completedSiteCartierIso f N k p).hom ≫
          (restrictRaise (algebraMap A Â)).hom.app (Kp f N k p) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparisonCartier_alpha f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparison of the factorial site for `(p, J_p)`
commutes with étale restriction and the geometric pullback of prismatic cohomology. -/
theorem siteComparisonCartier_restrict [Smooth f] :
    (siteComparisonCartier f N k p J).hom ≫ (V).map ((Rs).map d) =
      (raise A).map ((completeAtCartier G p).map (siteRestriction π f N k)) ≫
        (siteComparisonCartier (π ≫ f) N k p J).hom := by
  rw [siteComparisonCartier_eq, siteComparisonCartier_eq]
  exact paste (map_square (raise A)
    ((completeAtChange G p).inv.naturality (siteRestriction π f N k)).symm)
    (siteComparison_restrict π f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence for `(p, J_p)` commutes with
restriction to étale schemes. -/
theorem etaleComparisonCartier_restrict [Smooth f] :
    (etaleComparisonCartier f N k p J).hom ≫ (V).map ((Rs).map d) =
      (raise A).map ((completeAtCartier G p).map (etaleRestriction π f N k)) ≫
        (etaleComparisonCartier (π ≫ f) N k p J).hom :=
  paste (map_square (raise A) (inverse_square (factorialEtaleCartierIso f N k p)
    (factorialEtaleCartierIso (π ≫ f) N k p) (factorialEtaleCartierIso_restrict π f N k p)))
    (siteComparisonCartier_restrict π f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparison of the factorial site for `(p, J_p)`
does not depend on the joint completion of the base. -/
theorem siteComparisonCartier_joint [Smooth f] (J₁ : JointCompletion N) :
    (siteComparisonCartier f N k p J).hom ≫ (V).map (eqToHom (source_eq f p J J₁)) =
      (siteComparisonCartier f N k p J₁).hom := by
  rw [siteComparisonCartier_eq, siteComparisonCartier_eq]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparison_joint f N k p J J₁))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence for `(p, J_p)` does not
depend on the joint completion of the base. -/
theorem etaleComparisonCartier_joint [Smooth f] (J₁ : JointCompletion N) :
    (etaleComparisonCartier f N k p J).hom ≫ (V).map (eqToHom (source_eq f p J J₁)) =
      (etaleComparisonCartier f N k p J₁).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparisonCartier_joint f N k p J J₁))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, with Definition II.1.3.1.1. For the two choices of
the algebra of fractions, the comparisons for `(p, J_p)` with the same prismatic cohomology
correspond under the canonical identification `fractionChange` of the complexes `K_p(X)`. -/
theorem siteComparisonCartier_fractions [Smooth f] (k₁ k₂ : AllOrders.Choice) :
    (siteComparisonCartier f N k₁ p J).hom ≫ (V).map (canonicalAlpha f N k₂ p J).hom =
      ((raise A).map (completedSiteCartierIso f N k₁ p).hom ≫
        (restrictRaise (algebraMap A Â)).hom.app (Kp f N k₁ p)) ≫
          (V).map (fractionChange f N p J k₁ k₂).hom := by
  have h : (canonicalAlpha f N k₁ p J).inv ≫ (canonicalAlpha f N k₂ p J).hom =
      (fractionChange f N p J k₁ k₂).hom :=
    (Iso.inv_comp_eq _).mpr
      (congrArg Iso.hom (canonicalAlpha_fractionChange f N p J k₁ k₂)).symm
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (((V).map_comp _ _).symm.trans (congrArg (V).map h)))

end Comparison

end Masullo.ADIV.CompletedEtaleComparison
