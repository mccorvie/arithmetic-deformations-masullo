module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Comparison
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Witness
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise

/-!
# Naturality of the second equivalence for maps of smooth schemes

Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10), for an arbitrary map
`g : Y ⟶ X` of smooth `A₀`-schemes. No étaleness is assumed.

The pullback on `LΛ_(p,I) C_A^fac` is induced by composition of smooth tests with `g`. To write it we
need, for each scheme, a map from the derived limit over its smooth tests to `C_A^fac`. Two such maps
are available. Both go through the chart complex, and they use two comparisons of the chart complex with
the uncompleted site whose existence is proved separately: `universalWitness`, chosen for all diagrams of
rings at once, and `siteWitness`, chosen in the construction of `facToEt`.

* `directPullbackAt` is the pullback for the first choice. For it the comparison `siteComparison` is
  natural (`siteComparison_direct_natural`), with no further hypothesis.
* `directEtaleComparison` is the resulting equivalence `LΛ_(p,I) C_A^et ≃ RΓ_Δ(-_p^(1)/B)`. It is natural
  for the pullback `etalePullbackAt` along every `g` (`directEtaleComparison_natural`).
* `sitePullbackAt` is the pullback for the second choice. It is the conjugate of `directPullbackAt` by
  the completions of the automorphisms `witnessDefect` of `C_A^fac(X)` and `C_A^fac(Y)`
  (`sitePullbackAt_defect`). So naturality of `siteComparison` for `sitePullbackAt` is equivalent to the
  equation that these automorphisms commute with `directPullbackAt`
  (`siteComparison_natural_iff_defect`). It holds if the two choices agree at `X` and at `Y`
  (`siteComparison_natural_of_witness`). We do not prove that they agree. The same holds for the
  equivalence `etaleComparison`, which differs from `directEtaleComparison` by the completion of
  `witnessDefect` (`etaleComparison_defect`).
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison PrimewiseComparisonUncompleted UncompletedSiteCompletion
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison.Prismatic
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] SmoothOver.smooth

universe u

section Paste

variable {C : Type*} [Category* C]

-- Compare the two ways around a square after the universal map `s ≫ n`.
private theorem natural_ends {S S' T T' K K' D D' E E' : C} {s : S ⟶ T} {n : T ⟶ K} {κ : K ⟶ D}
    {a : D ⟶ E} {s' : S' ⟶ T'} {n' : T' ⟶ K'} {κ' : K' ⟶ D'} {a' : D' ⟶ E'} {j : S ⟶ E}
    {j' : S' ⟶ E'} {ρ : S ⟶ S'} {δ : K ⟶ K'} {π : D ⟶ D'} {q : E ⟶ E'}
    (h₁ : s ≫ n ≫ κ ≫ a = j) (h₁' : s' ≫ n' ≫ κ' ≫ a' = j') (h₂ : j ≫ q = ρ ≫ j')
    (h₃ : a ≫ q = π ≫ a') (h₄ : s ≫ n ≫ δ = ρ ≫ s' ≫ n') :
    (s ≫ n) ≫ (κ ≫ π) ≫ a' = (s ≫ n) ≫ (δ ≫ κ') ≫ a' := by
  have e₁ : (s ≫ n) ≫ (κ ≫ π) ≫ a' = j ≫ q := by
    rw [← h₁]
    simp only [Category.assoc, h₃]
  have e₂ : (s ≫ n) ≫ (δ ≫ κ') ≫ a' = ρ ≫ j' := by
    rw [← h₁']
    simp only [Category.assoc]
    rw [← reassoc_of% h₄]
  rw [e₁, e₂, h₂]

private theorem map_ends {D : Type*} [Category* D] (F : C ⥤ D) {S S' T T' K K' : C} {s : S ⟶ T}
    {n : T ⟶ K} {δ : K ⟶ K'} {ρ : S ⟶ S'} {s' : S' ⟶ T'} {n' : T' ⟶ K'}
    (h : s ≫ n ≫ δ = ρ ≫ s' ≫ n') :
    F.map s ≫ F.map n ≫ F.map δ = F.map ρ ≫ F.map s' ≫ F.map n' := by
  simp only [← F.map_comp, h]

end Paste

section Natural

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)
  {X Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

local notation "b" => UncompletedSiteCompletion.generator N
local notation "ι" => DerivedCategory.Plus.ι
local notation "uS(" W ")" => NatTrans.app (primeCompletionUnitO G p)
  (Functor.obj ι (siteCohomology (SmoothOver.structureMap W) N k))
local notation "Λ" => completeAtPrime G p

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Pullback on `LΛ_(p,I) C_A^fac` along an arbitrary map of
smooth `A₀`-schemes, induced by composition of smooth tests. The smooth tests are compared with the
uncompleted site by `directToSite`, which is natural for all diagrams of rings. -/
@[expose] def directPullbackAt (g : Y ⟶ X) :
    (Λ).obj (siteCohomology X.structureMap N k) ⟶ (Λ).obj (siteCohomology Y.structureMap N k) :=
  haveI := completeAtPrime_directToSite_isIso N k p X
  inv ((Λ).map (directToSite N k X)) ≫
    (Λ).map ((testRestriction g).app (beforeCompletion N k)) ≫ (Λ).map (directToSite N k Y)

/-- The pullback `directPullbackAt` is induced by composition of smooth tests. -/
theorem directPullbackAt_tests (g : Y ⟶ X) :
    (Λ).map (directToSite N k X) ≫ directPullbackAt N k p g =
      (Λ).map ((testRestriction g).app (beforeCompletion N k)) ≫ (Λ).map (directToSite N k Y) := by
  have := completeAtPrime_directToSite_isIso N k p X
  exact IsIso.hom_inv_id_assoc _ _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On the cohomology of the sites of all smooth tests the
pullback `directPullbackAt` is the explicit restriction along composition with `g`. -/
theorem directPullbackAt_smooth (g : Y ⟶ X) :
    (Λ).map (smoothToSite X.structureMap N k) ≫ directPullbackAt N k p g =
      (Λ).map (smoothRestriction N k (SmoothOver.map g) (SmoothOver.map_structureMap g)) ≫
        (Λ).map (smoothToSite Y.structureMap N k) := by
  have := testDirect_isIso N k (SmoothChart.toPresentation X.structureMap)
  have h₀ : IsIso ((Λ).map (testDirect N k (SmoothChart.toPresentation X.structureMap))) :=
    Functor.map_isIso _ _
  have h₁ := (congrArg (Λ).map (testDirect_charts N k X)).symm.trans ((Λ).map_comp _ _)
  have h₂ := (congrArg (Λ).map (testDirect_charts N k Y)).symm.trans ((Λ).map_comp _ _)
  have h₃ := ((Λ).map_comp _ _).symm.trans ((congrArg (Λ).map (testDirect_natural N k g)).trans
    ((Λ).map_comp _ _))
  refine h₀.epi_of_iso.left_cancellation _ _ ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans ?_)
  refine (directPullbackAt_tests N k p g).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans (Category.assoc _ _ _))

variable [Fact p.val.Prime] (J : JointCompletion N)

local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "TC" => total (CompletedBase (JointCompletion.prism J) p)

private theorem direct_unit (g : Y ⟶ X) :
    (raise A).map ((ι).map (smoothToSite X.structureMap N k)) ≫ (raise A).map uS(X) ≫
        (raise A).map (directPullbackAt N k p g) =
      (raise A).map ((ι).map (smoothRestriction N k (SmoothOver.map g)
        (SmoothOver.map_structureMap g))) ≫
          (raise A).map ((ι).map (smoothToSite Y.structureMap N k)) ≫ (raise A).map uS(Y) := by
  let η := primeCompletionUnitO G p
  have h₁ := η.naturality ((ι).map (smoothToSite X.structureMap N k))
  have h₂ := η.naturality ((ι).map (smoothToSite Y.structureMap N k))
  have h₃ := η.naturality ((ι).map (smoothRestriction N k (SmoothOver.map g)
    (SmoothOver.map_structureMap g)))
  have h : (ι).map (smoothToSite X.structureMap N k) ≫ uS(X) ≫ directPullbackAt N k p g =
      (ι).map (smoothRestriction N k (SmoothOver.map g) (SmoothOver.map_structureMap g)) ≫
        (ι).map (smoothToSite Y.structureMap N k) ≫ uS(Y) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (directPullbackAt_smooth N k p g)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃.symm).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂.symm)
  exact map_ends (raise A) h

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10). The comparison
`LΛ_(p,I) C_A^fac ≃ RΓ_Δ(-_p^(1)/B)` is natural for an arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes,
where the pullback on the factorial side is `directPullbackAt` and on the prismatic side the geometric
pullback along `Y_p^(1) ⟶ X_p^(1)`. -/
theorem siteComparison_direct_natural (g : Y ⟶ X) :
    (siteComparison X.structureMap N k p J).hom ≫ (V).map ((Rs).map (prismaticPullback N p J g)) =
      (raise A).map (directPullbackAt N k p g) ≫ (siteComparison Y.structureMap N k p J).hom := by
  let E := adamsPresentations N k p J
  have hY := smoothAdams_isIso N k p Y J E
  have hs : PrimeUniversal b (p.val : A)
      ((raise A).map ((ι).map (smoothToSite X.structureMap N k)) ≫ (raise A).map uS(X)) :=
    (smoothToSite_universal N k p X).comp (raised_unit_universal N p _)
  have hE := smoothAlgebra_complete N k p J E Y.structureMap
  have h₃ : (V).map ((Rs).map (smoothAdams E X.structureMap)) ≫ (V).map ((Rs).map ((TC).map
      (smoothAlgebraPull E (SmoothOver.map g) (SmoothOver.map_structureMap g)))) =
      (V).map ((Rs).map (prismaticPullback N p J g)) ≫ (V).map ((Rs).map (smoothAdams E Y.structureMap)) :=
    (((Rs) ⋙ (V)).map_comp _ _).symm.trans ((congrArg ((Rs) ⋙ (V)).map
      (smoothAdams_push E (SmoothOver.map g) (SmoothOver.map_structureMap g))).trans
        (((Rs) ⋙ (V)).map_comp _ _))
  refine hY.mono_of_iso.right_cancellation _ _ ((hs _ hE.1 hE.2).injective ?_)
  exact natural_ends (siteComparison_smoothJoint N k p X J E) (siteComparison_smoothJoint N k p Y J E)
    (smoothJoint_push N k p J E (SmoothOver.map g) (SmoothOver.map_structureMap g)) h₃
    (direct_unit N k p g)

end Natural

section Defect

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)
  {X Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

local notation "Λ" => completeAtPrime G p
local notation "δ(" W ")" => CategoryTheory.Functor.map (completeAtPrime G p)
  (Iso.hom (witnessDefect N k (SmoothOver.structureMap W)))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The pullbacks for the two choices differ exactly by the
completions of the automorphisms `witnessDefect` at `X` and at `Y`. -/
theorem sitePullbackAt_defect (g : Y ⟶ X) :
    sitePullbackAt N k p g ≫ δ(Y) = δ(X) ≫ directPullbackAt N k p g := by
  have h₀ := completeAtPrime_testsToSite_isIso N k p X
  have h (W : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))) :
      (Λ).map (testsToSite N k W) ≫ δ(W) = (Λ).map (directToSite N k W) :=
    ((Λ).map_comp _ _).symm.trans (congrArg (Λ).map (testsToSite_witnessDefect N k W))
  refine h₀.epi_of_iso.left_cancellation _ _ ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (sitePullbackAt_tests N k p g)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h Y)).trans ?_)
  refine (directPullbackAt_tests N k p g).symm.trans ?_
  exact (congrArg (· ≫ _) (h X).symm).trans (Category.assoc _ _ _)

/-- If the two choices agree at `X` and at `Y`, then the two pullbacks agree. -/
theorem sitePullbackAt_eq_direct (g : Y ⟶ X)
    (hX : siteWitness N k X.structureMap = universalWitness N k X.structureMap)
    (hY : siteWitness N k Y.structureMap = universalWitness N k Y.structureMap) :
    sitePullbackAt N k p g = directPullbackAt N k p g := by
  have h (W : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))
      (hW : siteWitness N k W.structureMap = universalWitness N k W.structureMap) : δ(W) = 𝟙 _ :=
    (congrArg (fun e => (Λ).map (Iso.hom e)) ((witnessDefect_eq_refl_iff N k W.structureMap).mpr hW)).trans
      ((Λ).map_id _)
  have e := sitePullbackAt_defect N k p g
  rw [h X hX, h Y hY, Category.comp_id, Category.id_comp] at e
  exact e

variable [Fact p.val.Prime] (J : JointCompletion N)

local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Naturality of the comparison `siteComparison` along
`g` for the pullback `sitePullbackAt` is equivalent to the equality of the two pullbacks. -/
theorem siteComparison_natural_iff_direct (g : Y ⟶ X) :
    (siteComparison X.structureMap N k p J).hom ≫ (V).map ((Rs).map (prismaticPullback N p J g)) =
        (raise A).map (sitePullbackAt N k p g) ≫ (siteComparison Y.structureMap N k p J).hom ↔
      sitePullbackAt N k p g = directPullbackAt N k p g := by
  have := SmallModel.raise_faithful (R := A)
  rw [siteComparison_direct_natural]
  exact ⟨fun h => ((raise A).map_injective ((cancel_mono _).mp h)).symm,
    fun h => congrArg (fun t => (raise A).map t ≫ _) h.symm⟩

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Naturality of the comparison `siteComparison` along
`g` for the pullback `sitePullbackAt` is equivalent to the equation that the completions of the
automorphisms `witnessDefect` commute with `directPullbackAt`. -/
theorem siteComparison_natural_iff_defect (g : Y ⟶ X) :
    (siteComparison X.structureMap N k p J).hom ≫ (V).map ((Rs).map (prismaticPullback N p J g)) =
        (raise A).map (sitePullbackAt N k p g) ≫ (siteComparison Y.structureMap N k p J).hom ↔
      δ(X) ≫ directPullbackAt N k p g = directPullbackAt N k p g ≫ δ(Y) := by
  have hY : IsIso δ(Y) := ((Λ).mapIso (witnessDefect N k Y.structureMap)).isIso_hom
  rw [siteComparison_natural_iff_direct, ← sitePullbackAt_defect]
  exact (cancel_mono δ(Y)).symm

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. If the comparison chosen for `facToEt` agrees at `X`
and at `Y` with the comparison chosen for all diagrams, then `siteComparison` is natural along `g` for
the pullback `sitePullbackAt`. The two hypotheses are equations between chosen witnesses, which are not
proved. -/
theorem siteComparison_natural_of_witness (g : Y ⟶ X)
    (hX : siteWitness N k X.structureMap = universalWitness N k X.structureMap)
    (hY : siteWitness N k Y.structureMap = universalWitness N k Y.structureMap) :
    (siteComparison X.structureMap N k p J).hom ≫ (V).map ((Rs).map (prismaticPullback N p J g)) =
      (raise A).map (sitePullbackAt N k p g) ≫ (siteComparison Y.structureMap N k p J).hom :=
  (siteComparison_natural_iff_direct N k p J g).mpr (sitePullbackAt_eq_direct N k p g hX hY)

end Defect

section Etale

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)
  (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))) {Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

local notation "Λ" => completeAtPrime G p
local notation "δ(" W ")" => CategoryTheory.Functor.map (completeAtPrime G p)
  (Iso.hom (witnessDefect N k (SmoothOver.structureMap W)))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). The first equivalence
`LΛ_(p,I) C_A^fac(X) ≃ LΛ_(p,I) C_A^et(X)` computed on the smooth tests of `X`, where the tests are
compared with the uncompleted site by `directToSite`. -/
@[expose] def directEtaleIso :
    (Λ).obj (siteCohomology X.structureMap N k) ≅ (Λ).obj (etaleCohomology X.structureMap N k) :=
  haveI := completeAtPrime_directToSite_isIso N k p X
  haveI := completeAtPrime_testsToEtale_isIso N k p X
  (asIso ((Λ).map (directToSite N k X))).symm ≪≫ asIso ((Λ).map (testsToEtale N k X))

/-- The equivalence `directEtaleIso` on the smooth tests. -/
theorem directEtaleIso_tests :
    (Λ).map (directToSite N k X) ≫ (directEtaleIso N k p X).hom = (Λ).map (testsToEtale N k X) := by
  have := completeAtPrime_directToSite_isIso N k p X
  exact IsIso.hom_inv_id_assoc _ _

/-- The first equivalence is `directEtaleIso` after the completion of `witnessDefect`. -/
theorem factorialEtaleIso_defect :
    (factorialEtaleIso X.structureMap N k p).hom = δ(X) ≫ (directEtaleIso N k p X).hom := by
  have h₀ := completeAtPrime_testsToSite_isIso N k p X
  have h₁ : (Λ).map (testsToSite N k X) ≫ δ(X) = (Λ).map (directToSite N k X) :=
    ((Λ).map_comp _ _).symm.trans (congrArg (Λ).map (testsToSite_witnessDefect N k X))
  have h₂ : (Λ).map (testsToSite N k X) ≫ (factorialEtaleIso X.structureMap N k p).hom =
      (Λ).map (testsToEtale N k X) :=
    (congrArg (_ ≫ ·) (factorialEtaleIso_hom X.structureMap N k p)).trans
      (((Λ).map_comp _ _).symm.trans (congrArg (Λ).map (testsToSite_facToEt N k X)))
  refine h₀.epi_of_iso.left_cancellation _ _ (h₂.trans ((directEtaleIso_tests N k p X).symm.trans ?_))
  exact (congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _)

variable {X} in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). The equivalence
`directEtaleIso` is natural for an arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes. -/
theorem directEtaleIso_natural (g : Y ⟶ X) :
    (directEtaleIso N k p X).hom ≫ etalePullbackAt N k p g =
      directPullbackAt N k p g ≫ (directEtaleIso N k p Y).hom := by
  have h₀ := completeAtPrime_directToSite_isIso N k p X
  refine h₀.epi_of_iso.left_cancellation _ _ ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (directEtaleIso_tests N k p X)).trans ?_)
  refine (etalePullbackAt_tests N k p g).trans ?_
  refine (congrArg (_ ≫ ·) (directEtaleIso_tests N k p Y)).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (directPullbackAt_tests N k p g)).symm.trans ?_)
  exact Category.assoc _ _ _

variable [Fact p.val.Prime] (J : JointCompletion N)

local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "P₀" => completedBP p (JointCompletion.normalization J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). The second equivalence
`LΛ_(p,I) C_A^et(X) ≃ RΓ_Δ(X_p^(1)/B)`, with the first equivalence computed by `directToSite`. -/
@[expose] def directEtaleComparison :
    (raise A).obj ((Λ).obj (etaleCohomology X.structureMap N k)) ≅
      (V).obj ((Rs).obj (RGammaDelta P₀ (adamsOver p (JointCompletion.normalization J)
        (JointCompletion.structureMap J X.structureMap)))) :=
  (raise A).mapIso (directEtaleIso N k p X).symm ≪≫ siteComparison X.structureMap N k p J

private theorem inverse_follow {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {S S' T T' : C}
    {Z Z' : D} (e : S ≅ T) (e' : S' ≅ T') {κ : F.obj S ⟶ Z} {κ' : F.obj S' ⟶ Z'} {s : S ⟶ S'}
    {t : T ⟶ T'} {z : Z ⟶ Z'} (h : e.hom ≫ t = s ≫ e'.hom) (h' : κ ≫ z = F.map s ≫ κ') :
    (F.map e.inv ≫ κ) ≫ z = F.map t ≫ F.map e'.inv ≫ κ' := by
  have h₁ : e.inv ≫ s = t ≫ e'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, h', ← Category.assoc, ← F.map_comp, h₁, F.map_comp, Category.assoc]

variable {X} in
/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10). The equivalence
`directEtaleComparison` is natural for an arbitrary map `g : Y ⟶ X` of smooth `A₀`-schemes: for the
pullback of the big étale hypersheaf, and for the geometric pullback of prismatic cohomology along
`Y_p^(1) ⟶ X_p^(1)`. -/
theorem directEtaleComparison_natural (g : Y ⟶ X) :
    (directEtaleComparison N k p X J).hom ≫ (V).map ((Rs).map (prismaticPullback N p J g)) =
      (raise A).map (etalePullbackAt N k p g) ≫ (directEtaleComparison N k p Y J).hom :=
  inverse_follow (raise A) (directEtaleIso N k p X) (directEtaleIso N k p Y)
    (directEtaleIso_natural N k p g) (siteComparison_direct_natural N k p J g)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The equivalence `etaleComparison` and the equivalence
`directEtaleComparison` differ by the completion of `witnessDefect` on `C_A^fac(X)`. -/
theorem etaleComparison_defect :
    (raise A).map (directEtaleIso N k p X).hom ≫ (etaleComparison X.structureMap N k p J).hom =
      (raise A).map (inv δ(X)) ≫ (siteComparison X.structureMap N k p J).hom := by
  have h₁ : (directEtaleIso N k p X).hom = inv δ(X) ≫ (factorialEtaleIso X.structureMap N k p).hom :=
    (IsIso.eq_inv_comp _).mpr (factorialEtaleIso_defect N k p X).symm
  refine (congrArg (· ≫ _) ((congrArg (raise A).map h₁).trans ((raise A).map_comp _ _))).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (etaleComparison_factorial X.structureMap N k p J))

variable {X} in
/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Naturality of the equivalence `etaleComparison`
along `g` is equivalent to the equation that the completions of the automorphisms `witnessDefect`
commute with `directPullbackAt`. -/
theorem etaleComparison_natural_iff_defect (g : Y ⟶ X) :
    (etaleComparison X.structureMap N k p J).hom ≫ (V).map ((Rs).map (prismaticPullback N p J g)) =
        (raise A).map (etalePullbackAt N k p g) ≫ (etaleComparison Y.structureMap N k p J).hom ↔
      δ(X) ≫ directPullbackAt N k p g = directPullbackAt N k p g ≫ δ(Y) :=
  (etaleComparison_natural_iff_site N k p J g).trans (siteComparison_natural_iff_defect N k p J g)

end Etale

end Masullo.ADIV.CompletedEtaleComparison
