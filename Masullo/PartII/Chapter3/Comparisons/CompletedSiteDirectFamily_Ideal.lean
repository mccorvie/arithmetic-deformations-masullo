module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteDirectFamily_Comparison
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteDirectFamily_Pullback
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteIdealChange

/-!
# The direct pair after completion at `(p, J_p)`

Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence: the ideal `(p, I)` in Equation
(II.3.7.1.10) may be replaced by `(p, J_p)`. The two ideals have the same radical, and the canonical
isomorphism `completeAtChange : LΛ_(p,I) ≅ LΛ_(p,J_p)` is determined by the two units. We construct the
pair at `(p, J_p)` from the same maps before completion as the pair at `(p, I)`:

* `directEtaleCartierIso` is the derived `(p, J_p)`-completion of `directFacToEt`;
* `directEtaleComparisonCartier` is its inverse followed by `siteComparisonCartier`, which is
  constructed from the unit of the completion at `(p, J_p)`;
* `directPullbackAtCartier` and `etalePullbackAtCartier` are the pullbacks induced by composition of
  smooth tests and by the big étale hypersheaf.

The change of ideal carries each of these to its counterpart for `(p, I)`. The naturality squares for
arbitrary maps, the values on étale maps, and the comparison of the two choices of fractions follow. The
base is any normalized global prism. It is not assumed complete or `I`-crystalline.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison UncompletedSiteCompletion StringCobar
open Masullo.ADIV.PrimeComparison.Prismatic PrimewiseComparisonUncompleted
open PrimewiseComparisonUncompleted.AdamsPullback
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] SmoothOver.smooth

universe u

section Categories

variable {C D : Type*} [Category* C] [Category* D]

private theorem map_then (P : C ⥤ D) {X Y Z : C} {W : D} {i : X ⟶ Y} {e : Y ⟶ Z} {a : X ⟶ Z}
    (h : i ≫ e = a) (t : P.obj Z ⟶ W) : P.map i ≫ P.map e ≫ t = P.map a ≫ t := by
  rw [← h, P.map_comp, Category.assoc]

private theorem map_square (P : C ⥤ D) {X Y X' Y' : C} {a : X ⟶ Y} {a' : X' ⟶ Y'} {r : X ⟶ X'}
    {s : Y ⟶ Y'} (h : a ≫ s = r ≫ a') : P.map a ≫ P.map s = P.map r ≫ P.map a' := by
  rw [← P.map_comp, h, P.map_comp]

private theorem inverse_square {X Y X' Y' : C} (a : X ≅ Y) (a' : X' ≅ Y') {r : X ⟶ X'}
    {s : Y ⟶ Y'} (h : a.hom ≫ s = r ≫ a'.hom) : a.inv ≫ r = s ≫ a'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem stack {X Y Z X' Y' Z' : C} {a : X ⟶ Y} {c : Y ⟶ Z} {a' : X' ⟶ Y'} {c' : Y' ⟶ Z'}
    {r : X ⟶ X'} {s : Y ⟶ Y'} {t : Z ⟶ Z'} (h : a ≫ s = r ≫ a') (h' : c ≫ t = s ≫ c') :
    (a ≫ c) ≫ t = r ≫ a' ≫ c' := by
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

-- Transport a commutative square with fixed target `t` along isomorphisms of the sources.
private theorem change_square {S S' K K' Z Z' : C} (e : S ≅ K) (e' : S' ≅ K') {m : S ⟶ Z}
    {m' : S' ⟶ Z'} {n : K ⟶ Z} {n' : K' ⟶ Z'} {r : S ⟶ S'} {s : K ⟶ K'} {t : Z ⟶ Z'}
    (h : m ≫ t = r ≫ m') (hr : r ≫ e'.hom = e.hom ≫ s) (hm : e.hom ≫ n = m) (hm' : e'.hom ≫ n' = m') :
    n ≫ t = s ≫ n' := by
  rw [← cancel_epi e.hom, ← Category.assoc, hm, h, ← hm', ← Category.assoc, hr, Category.assoc]

end Categories

section Pullback

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)
  {X Y Z : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

local notation "Λ" => completeAtPrime G p
local notation "Λ₁" => completeAtCartier G p
local notation "χ(" K ")" => NatTrans.app (Iso.hom (completeAtChange G p)) K

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map `directToSite` is an isomorphism after derived
`(p, J_p)`-completion. -/
theorem completeAtCartier_directToSite_isIso (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))) :
    IsIso ((Λ₁).map (directToSite N k X)) :=
  (NatIso.isIso_map_iff (completeAtChange G p) (directToSite N k X)).mp
    (completeAtPrime_directToSite_isIso N k p X)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Pullback on `LΛ_(p,J_p) C_A^fac` along an arbitrary map
of smooth `A₀`-schemes, induced by composition of smooth tests. -/
@[expose] def directPullbackAtCartier (g : Y ⟶ X) :
    (Λ₁).obj (siteCohomology X.structureMap N k) ⟶ (Λ₁).obj (siteCohomology Y.structureMap N k) :=
  haveI := completeAtCartier_directToSite_isIso N k p X
  inv ((Λ₁).map (directToSite N k X)) ≫
    (Λ₁).map ((testRestriction g).app (beforeCompletion N k)) ≫ (Λ₁).map (directToSite N k Y)

/-- The pullback `directPullbackAtCartier` is induced by composition of smooth tests. -/
theorem directPullbackAtCartier_tests (g : Y ⟶ X) :
    (Λ₁).map (directToSite N k X) ≫ directPullbackAtCartier N k p g =
      (Λ₁).map ((testRestriction g).app (beforeCompletion N k)) ≫ (Λ₁).map (directToSite N k Y) := by
  have := completeAtCartier_directToSite_isIso N k p X
  exact IsIso.hom_inv_id_assoc _ _

/-- The pullback `directPullbackAtCartier` is the only map induced by composition of smooth tests. -/
theorem directPullbackAtCartier_unique (g : Y ⟶ X)
    (t : (Λ₁).obj (siteCohomology X.structureMap N k) ⟶ (Λ₁).obj (siteCohomology Y.structureMap N k))
    (ht : (Λ₁).map (directToSite N k X) ≫ t =
      (Λ₁).map ((testRestriction g).app (beforeCompletion N k)) ≫ (Λ₁).map (directToSite N k Y)) :
    t = directPullbackAtCartier N k p g := by
  have := completeAtCartier_directToSite_isIso N k p X
  exact (cancel_epi _).mp (ht.trans (directPullbackAtCartier_tests N k p g).symm)

/-- The pullback `directPullbackAtCartier` along the identity is the identity. -/
theorem directPullbackAtCartier_id : directPullbackAtCartier N k p (𝟙 X) = 𝟙 _ := by
  refine (directPullbackAtCartier_unique N k p (𝟙 X) (𝟙 _) ?_).symm
  rw [testRestriction_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- The pullback `directPullbackAtCartier` along a composite is the composite of the pullbacks. -/
theorem directPullbackAtCartier_comp (g : Z ⟶ Y) (h : Y ⟶ X) :
    directPullbackAtCartier N k p (g ≫ h) =
      directPullbackAtCartier N k p h ≫ directPullbackAtCartier N k p g := by
  refine (directPullbackAtCartier_unique N k p (g ≫ h) _ ?_).symm
  rw [testRestriction_comp, Functor.map_comp, ← Category.assoc, directPullbackAtCartier_tests,
    Category.assoc, directPullbackAtCartier_tests, Category.assoc]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The change of ideal carries the pullback
`directPullbackAt` to `directPullbackAtCartier`, for an arbitrary map of smooth `A₀`-schemes. -/
theorem directPullbackAt_change (g : Y ⟶ X) :
    directPullbackAt N k p g ≫ χ(siteCohomology Y.structureMap N k) =
      χ(siteCohomology X.structureMap N k) ≫ directPullbackAtCartier N k p g := by
  have := completeAtPrime_directToSite_isIso N k p X
  let c := (completeAtChange G p).hom
  have h (W : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))) := c.naturality (directToSite N k W)
  have hg := c.naturality ((testRestriction g).app (beforeCompletion N k))
  refine (cancel_epi ((Λ).map (directToSite N k X))).mp ?_
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (directPullbackAt_tests N k p g)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h Y)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (directPullbackAtCartier_tests N k p g)).symm.trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h X)).symm.trans (Category.assoc _ _ _))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Pullback on `LΛ_(p,J_p) C_A^et` along an arbitrary map
of smooth `A₀`-schemes: the derived completion of the pullback of the big étale hypersheaf. -/
@[expose] def etalePullbackAtCartier (g : Y ⟶ X) :
    (Λ₁).obj (etaleCohomology X.structureMap N k) ⟶ (Λ₁).obj (etaleCohomology Y.structureMap N k) :=
  (Λ₁).map (etalePullback N k g)

/-- The change of ideal carries the pullback `etalePullbackAt` to `etalePullbackAtCartier`. -/
theorem etalePullbackAt_change (g : Y ⟶ X) :
    etalePullbackAt N k p g ≫ χ(etaleCohomology Y.structureMap N k) =
      χ(etaleCohomology X.structureMap N k) ≫ etalePullbackAtCartier N k p g :=
  (completeAtChange G p).hom.naturality (etalePullback N k g)

private theorem transport {C : Type*} [Category* C] {S S' K K' : C} (e : S ≅ K) (e' : S' ≅ K')
    {r r₁ : S ⟶ S'} {s s₁ : K ⟶ K'} (h : r ≫ e'.hom = e.hom ≫ s) (h₁ : r₁ ≫ e'.hom = e.hom ≫ s₁)
    (hr : r = r₁) : s = s₁ := by
  rw [← cancel_epi e.hom, ← h, hr, h₁]

/-- The pullback `etalePullbackAtCartier` along the identity is the identity. -/
theorem etalePullbackAtCartier_id : etalePullbackAtCartier N k p (𝟙 X) = 𝟙 _ :=
  transport ((completeAtChange G p).app _) ((completeAtChange G p).app _)
    (etalePullbackAt_change N k p (𝟙 X)) ((Category.id_comp _).trans (Category.comp_id _).symm)
    (etalePullbackAt_id N k p)

/-- The pullback `etalePullbackAtCartier` along a composite is the composite of the pullbacks. -/
theorem etalePullbackAtCartier_comp (g : Z ⟶ Y) (h : Y ⟶ X) :
    etalePullbackAtCartier N k p (g ≫ h) =
      etalePullbackAtCartier N k p h ≫ etalePullbackAtCartier N k p g := by
  refine transport ((completeAtChange G p).app _) ((completeAtChange G p).app _)
    (etalePullbackAt_change N k p (g ≫ h)) ?_ (etalePullbackAt_comp N k p g h)
  exact stack (etalePullbackAt_change N k p h) (etalePullbackAt_change N k p g)

end Pullback

section First

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))

local notation "Λ" => completeAtPrime G p
local notation "Λ₁" => completeAtCartier G p
local notation "χ(" K ")" => NatTrans.app (Iso.hom (completeAtChange G p)) K
local notation "ι" => DerivedCategory.Plus.ι

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map `directFacToEt` is an isomorphism after derived
completion at `(p, J_p)`. -/
theorem completeAtCartier_directFacToEt_isIso :
    IsIso ((Λ₁).map (directFacToEt X.structureMap N k)) :=
  (NatIso.isIso_map_iff (completeAtChange G p) (directFacToEt X.structureMap N k)).mp
    (directEtaleIso_hom N k p X ▸ (directEtaleIso N k p X).isIso_hom)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The first equivalence of the direct pair for the ideal
`(p, J_p)`: the derived `(p, J_p)`-completion of `directFacToEt`. -/
@[expose] def directEtaleCartierIso :
    (Λ₁).obj (siteCohomology X.structureMap N k) ≅ (Λ₁).obj (etaleCohomology X.structureMap N k) :=
  haveI := completeAtCartier_directFacToEt_isIso N k p X
  asIso ((Λ₁).map (directFacToEt X.structureMap N k))

/-- The first equivalence for `(p, J_p)` is the completion of `directFacToEt`. -/
theorem directEtaleCartierIso_hom :
    (directEtaleCartierIso N k p X).hom = (Λ₁).map (directFacToEt X.structureMap N k) := rfl

/-- On the smooth tests the first equivalence for `(p, J_p)` is the map to the étale hypersheaf. -/
theorem directEtaleCartierIso_tests :
    (Λ₁).map (directToSite N k X) ≫ (directEtaleCartierIso N k p X).hom =
      (Λ₁).map (testsToEtale N k X) :=
  ((Λ₁).map_comp _ _).symm.trans (congrArg (Λ₁).map (directToSite_directFacToEt N k X))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The change of ideal carries
`directEtaleIso` to `directEtaleCartierIso`. -/
theorem directEtaleIso_change :
    (directEtaleIso N k p X).hom ≫ χ(etaleCohomology X.structureMap N k) =
      χ(siteCohomology X.structureMap N k) ≫ (directEtaleCartierIso N k p X).hom :=
  (congrArg (· ≫ _) (directEtaleIso_hom N k p X)).trans
    ((completeAtChange G p).hom.naturality (directFacToEt X.structureMap N k))

/-- The unit of the étale side for `(p, J_p)`, restricted along `directFacToEt`. -/
theorem directEtale_cartier_unit :
    (ι).map (directFacToEt X.structureMap N k) ≫ (cartierCompletionUnitO G p).app
        ((ι).obj (etaleCohomology X.structureMap N k)) =
      (cartierCompletionUnitO G p).app ((ι).obj (siteCohomology X.structureMap N k)) ≫
        (directEtaleCartierIso N k p X).hom :=
  (cartierCompletionUnitO G p).naturality ((ι).map (directFacToEt X.structureMap N k))

variable {X} in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The first equivalence for `(p, J_p)` is natural for an
arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes. -/
theorem directEtaleCartierIso_natural {Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))} (g : Y ⟶ X) :
    (directEtaleCartierIso N k p X).hom ≫ etalePullbackAtCartier N k p g =
      directPullbackAtCartier N k p g ≫ (directEtaleCartierIso N k p Y).hom := by
  have := completeAtCartier_directToSite_isIso N k p X
  have h := ((Λ₁).map_comp _ _).symm.trans ((congrArg (Λ₁).map
    (testsToEtale_naturality N k g)).symm.trans ((Λ₁).map_comp _ _))
  refine (cancel_epi ((Λ₁).map (directToSite N k X))).mp ?_
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (directEtaleCartierIso_tests N k p X)).trans (h.trans ?_))
  refine (congrArg (_ ≫ ·) (directEtaleCartierIso_tests N k p Y)).symm.trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (directPullbackAtCartier_tests N k p g)).symm.trans (Category.assoc _ _ _))

end First

section Etale

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)

local notation "Λ₁" => completeAtCartier G p

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For `(p, J_p)` the pullback `directPullbackAtCartier`
along an étale map is the derived completion of the restriction of the uncompleted site. -/
theorem directPullbackAtCartier_etaleMap (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))
    {Y : Scheme.{u}} (π : Y ⟶ X.scheme) [Etale π] : directPullbackAtCartier N k p (etaleMap X π) =
      (Λ₁).map (siteRestriction π X.structureMap N k) :=
  (directPullbackAtCartier_unique N k p (etaleMap X π) _ (((Λ₁).map_comp _ _).symm.trans
    ((congrArg (Λ₁).map (directToSite_siteRestriction N k X π)).trans ((Λ₁).map_comp _ _)))).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For `(p, J_p)` the pullback `etalePullbackAtCartier`
along an étale map is the derived completion of the restriction of the étale hypersheaf. -/
theorem etalePullbackAtCartier_etaleMap (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))
    {Y : Scheme.{u}} (π : Y ⟶ X.scheme) [Etale π] : etalePullbackAtCartier N k p (etaleMap X π) =
      (Λ₁).map (etaleRestriction π X.structureMap N k) :=
  transport ((completeAtChange G p).app _) ((completeAtChange G p).app _)
    (etalePullbackAt_change N k p (etaleMap X π))
    ((completeAtChange G p).hom.naturality (etaleRestriction π X.structureMap N k))
    (etalePullbackAt_etaleMap N k p X π)

variable {X Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))} (g : Y ⟶ X) [Etale (SmoothOver.map g)]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For every morphism `g : Y ⟶ X` of smooth `A₀`-schemes
whose underlying map is étale, `directPullbackAtCartier` is the derived `(p, J_p)`-completion of the
restriction of the uncompleted site. -/
theorem directPullbackAtCartier_etale :
    directPullbackAtCartier N k p g = (Λ₁).map (siteRestrictionOver N k g) :=
  transport ((completeAtChange G p).app _) ((completeAtChange G p).app _)
    (directPullbackAt_change N k p g)
    ((completeAtChange G p).hom.naturality (siteRestrictionOver N k g))
    (directPullbackAt_etale N k p g)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For every morphism `g : Y ⟶ X` of smooth `A₀`-schemes
whose underlying map is étale, `etalePullbackAtCartier` is the derived `(p, J_p)`-completion of the
restriction of the étale hypersheaf. -/
theorem etalePullbackAtCartier_etale :
    etalePullbackAtCartier N k p g = (Λ₁).map (etaleRestrictionOver N k g) :=
  transport ((completeAtChange G p).app _) ((completeAtChange G p).app _)
    (etalePullbackAt_change N k p g)
    ((completeAtChange G p).hom.naturality (etaleRestrictionOver N k g))
    (etalePullbackAt_etale N k p g)

end Etale

section Second

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))
  [Fact p.val.Prime] (J : JointCompletion N)

local notation "Λ₁" => completeAtCartier G p
local notation "χ(" K ")" => NatTrans.app (Iso.hom (completeAtChange G p)) K
local notation "ι" => DerivedCategory.Plus.ι
local notation "f" => SmoothOver.structureMap X
local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "Δ₀" => RGammaDelta (completedBP p (JointCompletion.normalization J))
  (adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J f))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The second equivalence of the direct pair
for the ideal `(p, J_p)`: the inverse of `directEtaleCartierIso`, then the comparison of the uncompleted
site for `(p, J_p)`. -/
@[expose] def directEtaleComparisonCartier :
    (raise A).obj ((Λ₁).obj (etaleCohomology f N k)) ≅ (V).obj ((Rs).obj Δ₀) :=
  (raise A).mapIso (directEtaleCartierIso N k p X).symm ≪≫ siteComparisonCartier f N k p J

/-- The composite of the two equivalences for `(p, J_p)` is the comparison of the uncompleted site. -/
theorem directEtaleComparisonCartier_factorial :
    (raise A).map (directEtaleCartierIso N k p X).hom ≫ (directEtaleComparisonCartier N k p X J).hom =
      (siteComparisonCartier f N k p J).hom :=
  ((raise A).mapIso (directEtaleCartierIso N k p X)).hom_inv_id_assoc _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The change of ideal followed by the second
equivalence for `(p, J_p)` is the second equivalence `directEtaleComparison` for `(p, I)`. -/
theorem directEtaleComparison_change :
    (raise A).map χ(etaleCohomology f N k) ≫ (directEtaleComparisonCartier N k p X J).hom =
      (directEtaleComparison N k p X J).hom := by
  have h := map_square (raise A) (inverse_square (directEtaleIso N k p X)
    (directEtaleCartierIso N k p X) (directEtaleIso_change N k p X))
  have h₁ := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (siteComparisonCartier f N k p J).hom) h.symm).trans (Category.assoc _ _ _))
  exact h₁.trans (congrArg (_ ≫ ·) (siteComparison_change f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence for `(p, J_p)`, restricted along
`C_A^fac(X) → C_A^et(X) → LΛ_(p,J_p) C_A^et(X)` and evaluated on marked charts, is the joint completion
at the last vertex of every string of charts. -/
theorem directEtaleComparisonCartier_charts :
    (raise A).map ((ι).map (directFacToEt f N k) ≫
        (cartierCompletionUnitO G p).app ((ι).obj (etaleCohomology f N k))) ≫
      (directEtaleComparisonCartier N k p X J).hom ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom := by
  have h := (Category.assoc _ _ _).symm.trans (congrArg
    (· ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom))
      (directEtaleComparisonCartier_factorial N k p X J))
  exact (map_then (raise A) (directEtale_cartier_unit N k p X).symm _).symm.trans
    ((congrArg (_ ≫ ·) h).trans (siteComparisonCartier_charts f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence for `(p, J_p)` is the only map
which, restricted along `C_A^fac(X) → C_A^et(X) → LΛ_(p,J_p) C_A^et(X)`, is the joint completion of
strings of charts. In particular it does not depend on the equivalence for `(p, I)`. -/
theorem directEtaleComparisonCartier_hom_unique
    (t : (raise A).obj ((Λ₁).obj (etaleCohomology f N k)) ⟶ (V).obj ((Rs).obj Δ₀))
    (ht : (raise A).map ((ι).map (directFacToEt f N k) ≫
        (cartierCompletionUnitO G p).app ((ι).obj (etaleCohomology f N k))) ≫
        t ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom) :
    t = (directEtaleComparisonCartier N k p X J).hom := by
  have h := siteComparisonCartier_hom_unique f N k p J
    ((raise A).map (directEtaleCartierIso N k p X).hom ≫ t)
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((map_then (raise A) (directEtale_cartier_unit N k p X).symm _).trans ht))
  exact (Iso.eq_inv_comp ((raise A).mapIso (directEtaleCartierIso N k p X))).mpr h

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence for `(p, J_p)` does not depend on
the joint completion of the base. -/
theorem directEtaleComparisonCartier_joint (J₁ : JointCompletion N) :
    (directEtaleComparisonCartier N k p X J).hom ≫ (V).map (eqToHom (source_eq f p J J₁)) =
      (directEtaleComparisonCartier N k p X J₁).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparisonCartier_joint f N k p J J₁))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, with Definition II.1.3.1.1. For the two choices of the
algebra of fractions, the second equivalences for `(p, J_p)` with the same prismatic cohomology
correspond under the canonical identification `fractionChange` of the complexes `K_p(X)`. -/
theorem directEtaleComparisonCartier_fractions (k₁ k₂ : AllOrders.Choice) :
    (directEtaleComparisonCartier N k₁ p X J).hom ≫ (V).map (canonicalAlpha f N k₂ p J).hom =
      (raise A).map (directEtaleCartierIso N k₁ p X).inv ≫
        ((raise A).map (completedSiteCartierIso f N k₁ p).hom ≫
          (restrictRaise (algebraMap A Â)).hom.app (Kp f N k₁ p)) ≫
            (V).map (fractionChange f N p J k₁ k₂).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparisonCartier_fractions f N p J k₁ k₂))

variable {X} in
/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The comparison of the uncompleted site for
`(p, J_p)` is natural for an arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes. -/
theorem siteComparisonCartier_direct_natural {Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}
    (g : Y ⟶ X) :
    (siteComparisonCartier f N k p J).hom ≫ (V).map ((Rs).map (prismaticPullback N p J g)) =
      (raise A).map (directPullbackAtCartier N k p g) ≫
        (siteComparisonCartier Y.structureMap N k p J).hom :=
  change_square ((raise A).mapIso ((completeAtChange G p).app _))
    ((raise A).mapIso ((completeAtChange G p).app _)) (siteComparison_direct_natural N k p J g)
    (map_square (raise A) (directPullbackAt_change N k p g)) (siteComparison_change f N k p J)
    (siteComparison_change Y.structureMap N k p J)

variable {X} in
/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The second equivalence for `(p, J_p)` is natural for
an arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes. -/
theorem directEtaleComparisonCartier_natural {Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}
    (g : Y ⟶ X) :
    (directEtaleComparisonCartier N k p X J).hom ≫ (V).map ((Rs).map (prismaticPullback N p J g)) =
      (raise A).map (etalePullbackAtCartier N k p g) ≫ (directEtaleComparisonCartier N k p Y J).hom :=
  change_square ((raise A).mapIso ((completeAtChange G p).app _))
    ((raise A).mapIso ((completeAtChange G p).app _)) (directEtaleComparison_natural N k p J g)
    (map_square (raise A) (etalePullbackAt_change N k p g)) (directEtaleComparison_change N k p X J)
    (directEtaleComparison_change N k p Y J)

variable {Y : Scheme.{u}} (π : Y ⟶ X.scheme) [Etale π]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The first equivalence for `(p, J_p)` commutes with the
restrictions of the two sites along an étale map. -/
theorem directEtaleCartierIso_restrict :
    (directEtaleCartierIso N k p X).hom ≫ (Λ₁).map (etaleRestriction π f N k) =
      (Λ₁).map (siteRestriction π f N k) ≫ (directEtaleCartierIso N k p (etaleSource X π)).hom :=
  map_square (Λ₁) (directFacToEt_restrict π f N k)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The second equivalence for `(p, J_p)` commutes with
restriction to étale schemes. -/
theorem directEtaleComparisonCartier_restrict :
    (directEtaleComparisonCartier N k p X J).hom ≫ (V).map ((Rs).map (deltaPullback
        (completedBP p (JointCompletion.normalization J)) (overMap π f N p J))) =
      (raise A).map ((Λ₁).map (etaleRestriction π f N k)) ≫
        (directEtaleComparisonCartier N k p (etaleSource X π) J).hom :=
  (directEtaleComparisonCartier_natural N k p J (etaleMap X π)).trans (congrArg (· ≫ _)
    (congrArg (raise A).map (etalePullbackAtCartier_etaleMap N k p X π)))

end Second

end Masullo.ADIV.CompletedEtaleComparison
