module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasLevelsNaturality_Tests
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality

/-!
# Naturality of the explicit comparisons for maps of smooth schemes

Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10), for an arbitrary map
`g : Y ⟶ X` of smooth `A₀`-schemes. The first comparison is the derived `(p, I)`-completion of the
explicit map `viaLevels` from `C_A^fac(X)` to `C_A^et(X)`. Its definition does not use the
isomorphism chosen in `comparison_natural`.

* `completeAtPrime_viaLevels_isIso`: the completion of `viaLevels` is an isomorphism,
  `levelsEtaleIso`.
* `levelsEtaleIso_natural`: it is natural for the pullbacks `directPullbackAt` on `C_A^fac` and
  `etalePullbackAt` on `C_A^et`. The proof computes `directPullbackAt` on the smooth tests by the map
  `stringsToSite` (`directPullbackAt_strings`), and cancels this map after completion.
* `levelsEtaleComparison_natural`: the resulting equivalence of the completion of `C_A^et(X)` with
  prismatic cohomology is natural for the same pullbacks.

We do not compare `levelsEtaleIso` with the isomorphism `directEtaleIso`, which uses a comparison
chosen for all diagrams of rings.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.LevelsNaturality

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison PrimewiseComparisonUncompleted UncompletedSiteCompletion
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison.Prismatic
open CompletedEtaleComparison

universe u

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] SmoothOver.smooth

section Paste

private theorem inverse_follow {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {S S' T T' : C}
    {Z Z' : D} (e : S ≅ T) (e' : S' ≅ T') {κ : F.obj S ⟶ Z} {κ' : F.obj S' ⟶ Z'} {s : S ⟶ S'}
    {t : T ⟶ T'} {z : Z ⟶ Z'} (h : e.hom ≫ t = s ≫ e'.hom) (h' : κ ≫ z = F.map s ≫ κ') :
    (F.map e.inv ≫ κ) ≫ z = F.map t ≫ F.map e'.inv ≫ κ' := by
  have h₁ : e.inv ≫ s = t ≫ e'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, h', ← Category.assoc, ← F.map_comp, h₁, F.map_comp, Category.assoc]

end Paste

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)
  (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))) {Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

local notation "Λ" => completeAtPrime G p

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map `stringsToSite` from the smooth tests to
`C_A^fac(X)` is an isomorphism after derived `(p, I)`-completion. -/
theorem completeAtPrime_stringsToSite_isIso : IsIso ((Λ).map (stringsToSite N k X)) := by
  have h₀ := testStringInverse_isIso N k (SmoothChart.toPresentation X.structureMap)
  have h₁ : IsIso ((Λ).map (testStringInverse N k (SmoothChart.toPresentation X.structureMap))) :=
    Functor.map_isIso _ _
  have h₂ := completeAtPrime_smoothToSite_isIso N k p X
  have e := (congrArg (Λ).map (testStringInverse_charts N k X)).symm.trans ((Λ).map_comp _ _)
  exact (congrArg IsIso e).mpr (IsIso.comp_isIso' h₁ h₂)

/-- The completed form of `stringsToSite_viaLevels`. -/
theorem completeAtPrime_stringsToSite_viaLevels :
    (Λ).map (stringsToSite N k X) ≫ (Λ).map (viaLevels N k X) = (Λ).map (testsToEtale N k X) :=
  ((Λ).map_comp _ _).symm.trans (congrArg (Λ).map (stringsToSite_viaLevels N k X))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). The derived
`(p, I)`-completion of the explicit map `viaLevels` from `C_A^fac(X)` to `C_A^et(X)` is an
isomorphism. -/
theorem completeAtPrime_viaLevels_isIso : IsIso ((Λ).map (viaLevels N k X)) := by
  have h₁ := completeAtPrime_stringsToSite_isIso N k p X
  have h₂ := completeAtPrime_testsToEtale_isIso N k p X
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₁
    ((congrArg IsIso (completeAtPrime_stringsToSite_viaLevels N k p X)).mpr h₂)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). The first equivalence
`LΛ_(p,I) C_A^fac(X) ≃ LΛ_(p,I) C_A^et(X)`, as the completion of the explicit map `viaLevels`. -/
@[expose] def levelsEtaleIso :
    (Λ).obj (siteCohomology X.structureMap N k) ≅ (Λ).obj (etaleCohomology X.structureMap N k) :=
  haveI := completeAtPrime_viaLevels_isIso N k p X
  asIso ((Λ).map (viaLevels N k X))

/-- The map underlying `levelsEtaleIso` is the completion of `viaLevels`. -/
theorem levelsEtaleIso_hom : (levelsEtaleIso N k p X).hom = (Λ).map (viaLevels N k X) := rfl

section Natural
variable {X}

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The pullback `directPullbackAt` along an arbitrary map
`g : Y ⟶ X` of smooth `A₀`-schemes is induced by composition of smooth tests with `g`, where the tests
are compared with the uncompleted sites through strings. -/
theorem directPullbackAt_strings (g : Y ⟶ X) :
    (Λ).map (stringsToSite N k X) ≫ directPullbackAt N k p g =
      (Λ).map ((testRestriction g).app (beforeCompletion N k)) ≫ (Λ).map (stringsToSite N k Y) := by
  have h₁ := (congrArg (Λ).map (testStringInverse_charts N k X)).symm.trans ((Λ).map_comp _ _)
  have h₂ := (congrArg (Λ).map (testStringInverse_charts N k Y)).symm.trans ((Λ).map_comp _ _)
  have h₃ := ((Λ).map_comp _ _).symm.trans ((congrArg (Λ).map (testStringInverse_natural N k g)).trans
    ((Λ).map_comp _ _))
  refine (congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (directPullbackAt_smooth N k p g)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃.symm).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂.symm)

/-- The pullback `directPullbackAt` is the only map induced by composition of smooth tests through
`stringsToSite`. -/
theorem directPullbackAt_strings_unique (g : Y ⟶ X)
    (t : (Λ).obj (siteCohomology X.structureMap N k) ⟶ (Λ).obj (siteCohomology Y.structureMap N k))
    (ht : (Λ).map (stringsToSite N k X) ≫ t =
      (Λ).map ((testRestriction g).app (beforeCompletion N k)) ≫ (Λ).map (stringsToSite N k Y)) :
    t = directPullbackAt N k p g := by
  have h := completeAtPrime_stringsToSite_isIso N k p X
  exact h.epi_of_iso.left_cancellation _ _ (ht.trans (directPullbackAt_strings N k p g).symm)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). The completion of the explicit
map `viaLevels` is natural for an arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes. -/
theorem completeAtPrime_viaLevels_natural (g : Y ⟶ X) :
    (Λ).map (viaLevels N k X) ≫ etalePullbackAt N k p g =
      directPullbackAt N k p g ≫ (Λ).map (viaLevels N k Y) := by
  have h₀ := completeAtPrime_stringsToSite_isIso N k p X
  refine h₀.epi_of_iso.left_cancellation _ _ ?_
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (completeAtPrime_stringsToSite_viaLevels N k p X)).trans ?_)
  refine (etalePullbackAt_tests N k p g).trans ?_
  refine (congrArg (_ ≫ ·) (completeAtPrime_stringsToSite_viaLevels N k p Y)).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (directPullbackAt_strings N k p g)).symm.trans ?_)
  exact Category.assoc _ _ _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). The first equivalence
`levelsEtaleIso` is natural for an arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes. -/
theorem levelsEtaleIso_natural (g : Y ⟶ X) :
    (levelsEtaleIso N k p X).hom ≫ etalePullbackAt N k p g =
      directPullbackAt N k p g ≫ (levelsEtaleIso N k p Y).hom :=
  completeAtPrime_viaLevels_natural N k p g

end Natural

section Second

variable [Fact p.val.Prime] (J : JointCompletion N)

local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "P₀" => completedBP p (JointCompletion.normalization J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). The second equivalence
`LΛ_(p,I) C_A^et(X) ≃ RΓ_Δ(X_p^(1)/B)`, where the first equivalence is the completion of the explicit
map `viaLevels`. -/
@[expose] def levelsEtaleComparison :
    (raise A).obj ((Λ).obj (etaleCohomology X.structureMap N k)) ≅
      (V).obj ((Rs).obj (RGammaDelta P₀ (adamsOver p (JointCompletion.normalization J)
        (JointCompletion.structureMap J X.structureMap)))) :=
  (raise A).mapIso (levelsEtaleIso N k p X).symm ≪≫ siteComparison X.structureMap N k p J

/-- The two equivalences compose to the comparison `siteComparison` of `C_A^fac(X)` with prismatic
cohomology. -/
theorem levelsEtaleComparison_site :
    (raise A).map ((Λ).map (viaLevels N k X)) ≫ (levelsEtaleComparison N k p X J).hom =
      (siteComparison X.structureMap N k p J).hom :=
  ((raise A).mapIso (levelsEtaleIso N k p X)).hom_inv_id_assoc _

variable {X} in
/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10). The second equivalence
`levelsEtaleComparison` is natural for an arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes: for the
pullback of the big étale hypersheaf, and for the geometric pullback of prismatic cohomology along
`Y_p^(1) ⟶ X_p^(1)`. -/
theorem levelsEtaleComparison_natural (g : Y ⟶ X) :
    (levelsEtaleComparison N k p X J).hom ≫ (V).map ((Rs).map (prismaticPullback N p J g)) =
      (raise A).map (etalePullbackAt N k p g) ≫ (levelsEtaleComparison N k p Y J).hom :=
  inverse_follow (raise A) (levelsEtaleIso N k p X) (levelsEtaleIso N k p Y)
    (levelsEtaleIso_natural N k p g) (siteComparison_direct_natural N k p J g)

end Second

end Masullo.ADIV.CompletedSiteAlgebras.LevelsNaturality
