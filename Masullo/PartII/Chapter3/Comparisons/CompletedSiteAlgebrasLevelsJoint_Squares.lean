module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasLevelsNaturality_Etale
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasLevels_Arrow
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteDirectFamily_Ideal

/-!
# Naturality for the comparisons normalized by strings

Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10).
The maps from the construction of the algebra arrows and from the computation on smooth
tests coincide before completion. We use the former throughout, with the pullbacks computed
by the latter. The two Cartier squares follow by changing the ideal at each vertex.
-/

public section

namespace Masullo.ADIV.CompletedSiteAlgebras.LevelsJoint

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison PrimewiseComparisonUncompleted UncompletedSiteCompletion
open PrimewiseComparisonUncompleted.AdamsPullback CompletedEtaleComparison ViaLevels
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison.Prismatic

attribute [local instance] HasDerivedCategory.standard SmoothOver.smooth
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Transport
variable {C D : Type*} [Category* C] [Category* D]

private theorem changeSquare {S T U W S₁ T₁ U₁ W₁ : C}
    (i : S ≅ S₁) {j : T ⟶ T₁} {l : U ⟶ U₁} {m : W ⟶ W₁}
    {a : S ⟶ T} {b : U ⟶ W} {r : S ⟶ U} {s : T ⟶ W}
    {c : S₁ ⟶ T₁} {d : U₁ ⟶ W₁} {t : S₁ ⟶ U₁} {v : T₁ ⟶ W₁}
    (h : a ≫ s = r ≫ b) (ha : a ≫ j = i.hom ≫ c) (hb : b ≫ m = l ≫ d)
    (hr : r ≫ l = i.hom ≫ t) (hs : s ≫ m = j ≫ v) : c ≫ v = t ≫ d := by
  rw [← cancel_epi i.hom, ← Category.assoc, ← ha, Category.assoc, ← hs,
    ← Category.assoc, h, Category.assoc, hb, ← Category.assoc, hr, Category.assoc]

private theorem changeSource (F : C ⥤ D) {S T U W : C} (i : S ≅ T) (j : U ≅ W)
    {r : S ⟶ U} {s : T ⟶ W} {P Q : D} {p : P ⟶ Q} {a : F.obj S ⟶ P}
    {b : F.obj U ⟶ Q} {c : F.obj T ⟶ P} {d : F.obj W ⟶ Q}
    (h : a ≫ p = F.map r ≫ b) (hr : r ≫ j.hom = i.hom ≫ s)
    (ha : F.map i.hom ≫ c = a) (hb : F.map j.hom ≫ d = b) :
    c ≫ p = F.map s ≫ d := by
  rw [← cancel_epi (F.map i.hom), ← Category.assoc, ha, h, ← hb, ← Category.assoc,
    ← F.map_comp, hr, F.map_comp, Category.assoc]

end Transport

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)

local notation "Λ" => completeAtPrime G p
local notation "ΛJ" => completeAtCartier G p

variable (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))
  {Y Z : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Both constructions use the same comparison
through strings, followed by passage to affine complexes and étale sections. -/
theorem viaLevels_eq :
    LevelsNaturality.viaLevels N k X = viaLevels X.structureMap N k := rfl

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The first isomorphisms agree by their maps. -/
theorem levelsEtaleIso_eq :
    LevelsNaturality.levelsEtaleIso N k p X = levelsIso X.structureMap N k p :=
  Iso.ext ((LevelsNaturality.levelsEtaleIso_hom N k p X).trans
    ((congrArg (Λ).map (viaLevels_eq N k X)).trans (levelsIso_hom X.structureMap N k p).symm))

section First
variable {X}

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The first arrow marked by the algebra
comparison commutes with pullback for every map of smooth schemes. -/
theorem levelsIso_natural (g : Y ⟶ X) :
    (levelsIso X.structureMap N k p).hom ≫ etalePullbackAt N k p g =
      directPullbackAt N k p g ≫ (levelsIso Y.structureMap N k p).hom := by
  rw [← levelsEtaleIso_eq, ← levelsEtaleIso_eq]
  exact LevelsNaturality.levelsEtaleIso_natural N k p g

/-- The first square determines pullback on the factorial site for the identity. -/
theorem directPullbackAt_id : directPullbackAt N k p (𝟙 X) = 𝟙 _ := by
  rw [← cancel_mono (levelsIso X.structureMap N k p).hom, ← levelsIso_natural,
    etalePullbackAt_id, Category.comp_id, Category.id_comp]

/-- The first square determines pullback on the factorial site for a composite. -/
theorem directPullbackAt_comp (g : Z ⟶ Y) (h : Y ⟶ X) :
    directPullbackAt N k p (g ≫ h) = directPullbackAt N k p h ≫ directPullbackAt N k p g := by
  rw [← cancel_mono (levelsIso Z.structureMap N k p).hom, ← levelsIso_natural,
    etalePullbackAt_comp, Category.assoc, ← levelsIso_natural,
    ← Category.assoc (directPullbackAt N k p h), ← levelsIso_natural, Category.assoc]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On all smooth tests the first square
is induced by restriction along composition with the given map. -/
theorem levelsIso_smooth (g : Y ⟶ X) :
    (Λ).map (smoothToSite X.structureMap N k) ≫ (levelsIso X.structureMap N k p).hom ≫
        etalePullbackAt N k p g =
      (Λ).map (smoothRestriction (f := X.structureMap) N k (SmoothOver.map g) (SmoothOver.map_structureMap g)) ≫
        (Λ).map (smoothToSite Y.structureMap N k) ≫ (levelsIso Y.structureMap N k p).hom := by
  rw [levelsIso_natural, ← Category.assoc, directPullbackAt_smooth, Category.assoc]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Transport the first square by the
canonical change of completion on both sites. -/
theorem levelsCartierIso_natural (g : Y ⟶ X) :
    (levelsCartierIso X.structureMap N k p).hom ≫ etalePullbackAtCartier N k p g =
      directPullbackAtCartier N k p g ≫ (levelsCartierIso Y.structureMap N k p).hom :=
  changeSquare ((completeAtChange G p).app _) (levelsIso_natural N k p g)
    (levelsIso_change X.structureMap N k p) (levelsIso_change Y.structureMap N k p)
    (directPullbackAt_change N k p g) (etalePullbackAt_change N k p g)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The same smooth tests compute the
factorial pullback for the Cartier ideal. -/
theorem directPullbackAtCartier_smooth (g : Y ⟶ X) :
    (ΛJ).map (smoothToSite X.structureMap N k) ≫ directPullbackAtCartier N k p g =
      (ΛJ).map (smoothRestriction (f := X.structureMap) N k (SmoothOver.map g) (SmoothOver.map_structureMap g)) ≫
        (ΛJ).map (smoothToSite Y.structureMap N k) :=
  changeSquare ((completeAtChange G p).app _) (directPullbackAt_smooth N k p g)
    ((completeAtChange G p).hom.naturality _) ((completeAtChange G p).hom.naturality _)
    ((completeAtChange G p).hom.naturality _) (directPullbackAt_change N k p g)

end First

variable [Fact p.val.Prime] (J : JointCompletion N)

local notation "V" => restrictAdicRaised G
local notation "Δmap(" g ")" => CategoryTheory.Functor.map (restrictAdicRaised G)
  (CategoryTheory.Functor.map (restrictBase (JointCompletion.prism J) p) (prismaticPullback N p J g))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second isomorphisms agree since
both are the inverse of the same first isomorphism followed by the site comparison. -/
theorem levelsEtaleComparison_eq :
    LevelsNaturality.levelsEtaleComparison N k p X J = levelsEtaleComparison X.structureMap N k p J := by
  apply Iso.ext
  exact congrArg (fun e => (raise A).map (Iso.inv e) ≫
    (siteComparison X.structureMap N k p J).hom) (levelsEtaleIso_eq N k p X)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Independence of the joint completion
of the base for the second arrow at the original ideal. -/
theorem levelsEtaleComparison_joint (J₁ : JointCompletion N) :
    (levelsEtaleComparison X.structureMap N k p J).hom ≫
        (V).map (eqToHom (source_eq X.structureMap p J J₁)) =
      (levelsEtaleComparison X.structureMap N k p J₁).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparison_joint X.structureMap N k p J J₁))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Independence of the joint completion
of the base for the second arrow at the Cartier ideal. -/
theorem levelsEtaleComparisonCartier_joint (J₁ : JointCompletion N) :
    (levelsEtaleComparisonCartier X.structureMap N k p J).hom ≫
        (V).map (eqToHom (source_eq X.structureMap p J J₁)) =
      (levelsEtaleComparisonCartier X.structureMap N k p J₁).hom :=
  (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (siteComparisonCartier_joint X.structureMap N k p J J₁))

section Fractions

local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "f" => SmoothOver.structureMap X

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Comparison with the marked complex
for a different choice of fractions uses the canonical change of fractions. -/
theorem levelsEtaleComparison_fractions (k₁ : AllOrders.Choice) :
    (levelsEtaleComparison f N k p J).hom ≫ (V).map (canonicalAlpha f N k₁ p J).hom =
      (raise A).map (levelsIso f N k p).inv ≫ (raisedSiteIso f N k p).hom ≫
        (V).map (fractionChange f N p J k k₁).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparison_fractions f N p J k k₁))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The same change of fractions
compares the marked complexes for the Cartier ideal. -/
theorem levelsEtaleComparisonCartier_fractions (k₁ : AllOrders.Choice) :
    (levelsEtaleComparisonCartier f N k p J).hom ≫ (V).map (canonicalAlpha f N k₁ p J).hom =
      (raise A).map (levelsCartierIso f N k p).inv ≫
        ((raise A).map (completedSiteCartierIso f N k p).hom ≫
          (restrictRaise (algebraMap A Â)).hom.app (Kp f N k p)) ≫
            (V).map (fractionChange f N p J k k₁).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparisonCartier_fractions f N p J k k₁))

end Fractions

section Second
variable {X}

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The second arrow marked by the
algebra comparison commutes with geometric pullback on the Adams twists. -/
theorem levelsEtaleComparison_natural (g : Y ⟶ X) :
    (levelsEtaleComparison X.structureMap N k p J).hom ≫ Δmap(g) =
      (raise A).map (etalePullbackAt N k p g) ≫ (levelsEtaleComparison Y.structureMap N k p J).hom := by
  rw [← levelsEtaleComparison_eq, ← levelsEtaleComparison_eq]
  exact LevelsNaturality.levelsEtaleComparison_natural N k p J g

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Transport the second square
by changing the étale completion, keeping the geometric pullback fixed. -/
theorem levelsEtaleComparisonCartier_natural (g : Y ⟶ X) :
    (levelsEtaleComparisonCartier X.structureMap N k p J).hom ≫ Δmap(g) =
      (raise A).map (etalePullbackAtCartier N k p g) ≫
        (levelsEtaleComparisonCartier Y.structureMap N k p J).hom :=
  changeSource (raise A) ((completeAtChange G p).app _) ((completeAtChange G p).app _)
    (levelsEtaleComparison_natural N k p J g) (etalePullbackAt_change N k p g)
    (levelsEtaleComparison_change X.structureMap N k p J)
    (levelsEtaleComparison_change Y.structureMap N k p J)

end Second

section Etale

omit [Fact p.val.Prime] in
/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Before completion the explicit
comparison commutes with restriction. The factorial pullback in its completed
naturality square is the completion of that same restriction. -/
theorem viaLevels_etaleMap {U : Scheme.{u}} (π : U ⟶ X.scheme) [Etale π] :
    (viaLevels X.structureMap N k ≫ etaleRestriction π X.structureMap N k =
      siteRestriction π X.structureMap N k ≫ viaLevels (π ≫ X.structureMap) N k) ∧
    directPullbackAt N k p (etaleMap X π) = (Λ).map (siteRestriction π X.structureMap N k) :=
  ⟨LevelsNaturality.viaLevels_restrict N k X π,
    LevelsNaturality.directPullbackAt_etaleMap N k p X π⟩

variable {X} (g : Y ⟶ X) [Etale (SmoothOver.map g)]

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Both squares specialize to the
actual restrictions of the sites for every étale map over the base. -/
theorem levels_restrict :
    ((levelsIso X.structureMap N k p).hom ≫ (Λ).map (etaleRestrictionOver N k g) =
      (Λ).map (siteRestrictionOver N k g) ≫ (levelsIso Y.structureMap N k p).hom) ∧
    (levelsEtaleComparison X.structureMap N k p J).hom ≫ Δmap(g) =
      (raise A).map ((Λ).map (etaleRestrictionOver N k g)) ≫
        (levelsEtaleComparison Y.structureMap N k p J).hom := by
  rw [← directPullbackAt_etale, ← etalePullbackAt_etale]
  exact ⟨levelsIso_natural N k p g, levelsEtaleComparison_natural N k p J g⟩

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Both transported squares
specialize to the Cartier completions of the restrictions of the sites. -/
theorem levelsCartier_restrict :
    ((levelsCartierIso X.structureMap N k p).hom ≫ (ΛJ).map (etaleRestrictionOver N k g) =
      (ΛJ).map (siteRestrictionOver N k g) ≫ (levelsCartierIso Y.structureMap N k p).hom) ∧
    (levelsEtaleComparisonCartier X.structureMap N k p J).hom ≫ Δmap(g) =
      (raise A).map ((ΛJ).map (etaleRestrictionOver N k g)) ≫
        (levelsEtaleComparisonCartier Y.structureMap N k p J).hom := by
  rw [← directPullbackAtCartier_etale, ← etalePullbackAtCartier_etale]
  exact ⟨levelsCartierIso_natural N k p g, levelsEtaleComparisonCartier_natural N k p J g⟩

end Etale

end Masullo.ADIV.CompletedSiteAlgebras.LevelsJoint
