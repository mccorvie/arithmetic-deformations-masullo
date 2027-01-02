module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Relation

/-!
# The comparison over a scheme and over an affinoid

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `X` be a scheme over a
complete field and `B` a strongly noetherian Tate pair with a morphism `a` from its spectrum to
`X`. We prove that the comparison map for `B` after restriction along `a` is the comparison map
for `X` followed by restriction along the morphism from the adic spectrum of `B` to the
analytification of `X`. The square holds in all degrees and for all constant coefficients.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
  TauCeti.ValuationSpectrum
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open PreAdicSpace Stacks.EtaleCohomology IntegralEtale
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Composite
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
  (F : C ⥤ D) (R : D ⥤ E)
  [F.IsContinuous J K] [R.IsContinuous K L] [R.IsCocontinuous K L] [(F ⋙ R).IsContinuous J L]
  [PreservesFiniteLimits F] [PreservesFiniteLimits (F ⋙ R)] [HasFiniteLimits C]
  {T : C} {U : D} {V : E} (t : IsTerminal T) (u : IsTerminal U) (v : IsTerminal V)

/-- Pullback along a composite followed by restriction along the second functor is pullback along
the first. -/
theorem restrictH_siteMap_comp (w : IsTerminal ((F ⋙ R).obj T)) (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf J Ab₁).obj A) n) :
    restrictH.{2} K L R n A ((siteMap J L (F ⋙ R) t v n).app A x) =
      (siteMap J K F t u n).app A x := by
  let θ : SectionMap J K L F R (F ⋙ R) :=
    { app M := ⟨{ app c := 𝟙 _
                  naturality _ _ f := (Category.comp_id _).trans (Category.id_comp _).symm }⟩
      naturality M N f := by
        apply ObjectProperty.hom_ext
        ext c
        rfl }
  refine restrictH_siteMap t u v θ w (fun M ↦ ?_) n A x
  have e : w.from (R.obj (F.obj T)) = 𝟙 _ := w.hom_ext _ _
  exact ((congrArg (fun k ↦ M.obj.map k.op) e).trans (M.obj.map_id _)).symm

end Composite

section Restriction
variable {V W : AdicSpace.{0}}

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Restriction of cohomology of the analytic étale site
along a morphism of locally noetherian analytic adic spaces, with constant coefficients. -/
def analyticRestriction (hV : V.IsLocallyNoetherianAnalytic)
    (hW : W.IsLocallyNoetherianAnalytic)
    (q : W ⟶ V) (n : ℕ) :
    siteH (AnalyticEtale.topology V) n ⟶ siteH (AnalyticEtale.topology W) n :=
  have := AnalyticEtale.finiteLimits hV
  have := AnalyticEtale.baseChange_continuous q hV hW
  have := AnalyticEtale.baseChange_preservesFiniteLimits q hV hW
  siteMap _ _ (AnalyticEtale.baseChange q hW) (AnalyticEtale.baseIsTerminal hV)
    (AnalyticEtale.baseIsTerminal hW) n

theorem analyticRestriction_def (hV : V.IsLocallyNoetherianAnalytic)
    (hW : W.IsLocallyNoetherianAnalytic)
    (q : W ⟶ V) (n : ℕ) :
    analyticRestriction hV hW q n =
      (have := AnalyticEtale.finiteLimits hV
       have := AnalyticEtale.baseChange_continuous q hV hW
       have := AnalyticEtale.baseChange_preservesFiniteLimits q hV hW
       siteMap _ _ (AnalyticEtale.baseChange q hW) (AnalyticEtale.baseIsTerminal hV)
         (AnalyticEtale.baseIsTerminal hW) n) := by
  rfl

end Restriction

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} {t : Y ⟶ Spec (CommRingCat.of K)}
  (D : SchemeCover s) (E : SchemeCover t)

/-- For analytifications the restriction is the pullback of `ProperBeta`. -/
theorem analyticPullback_eq_restriction (f : X ⟶ Y) (hf : f ≫ t = s) (n : ℕ) :
    analyticPullback D E f hf n =
      analyticRestriction (locallyNoetherian E) (locallyNoetherian D) (D.map E f hf) n := by
  rw [analyticPullback_def, analyticRestriction_def]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison map for a scheme, as the pullback of
cohomology along the analytification of étale schemes. This is the formula defining
`ProperBeta.algToAn`. -/
def globalComparison [Geometry D] (n : ℕ) :
    etaleFunctor X n ⟶ siteH (AnalyticEtale.topology D.space) n :=
  siteMap X.smallEtaleTopology (AnalyticEtale.topology D.space) (anEtale D)
    (etaleSiteTerminalIsTerminal X) (AnalyticEtale.baseIsTerminal (locallyNoetherian D)) n

theorem globalComparison_def [Geometry D] (n : ℕ) :
    globalComparison D n = siteMap X.smallEtaleTopology (AnalyticEtale.topology D.space)
      (anEtale D) (etaleSiteTerminalIsTerminal X)
      (AnalyticEtale.baseIsTerminal (locallyNoetherian D)) n := by
  rfl

theorem finiteEtaleMap_eq_siteMap (f : X ⟶ Y) (n : ℕ) :
    finiteEtaleMap f n = siteMap Y.smallEtaleTopology X.smallEtaleTopology
      (smallEtaleBaseChange f) (etaleSiteTerminalIsTerminal Y) (etaleSiteTerminalIsTerminal X)
        n := by
  refine NatTrans.ext (funext fun M ↦ AddCommGrpCat.ext fun x ↦ ?_)
  erw [finiteEtaleMap_apply, siteMap_apply]
  rfl

section Square
variable [Geometry D] {B : Test} [IsTateRing B.R] [IsStronglyNoetherian B.R] {p : ℕ}

local notation "Et" => Scheme.smallEtaleTopology (Spec (CommRingCat.of B.R))
local notation "An" => AnalyticEtale.topology B.space

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The comparison map for an affinoid after
restriction along a morphism from its spectrum to `X` is the comparison map for `X` followed by
restriction to the adic spectrum. -/
theorem globalComparison_square (hp : IsPseudoUniformizer (p : B.R))
    (a : Spec (CommRingCat.of B.R) ⟶ X)
    (h : ∃ c : Pair.Hom (base K) B.pair, a ≫ s = sp c.toRingHom)
    (n : ℕ) :
    finiteEtaleMap a n ≫ affinoidComparison B hp n =
      globalComparison D n ≫
        analyticRestriction (locallyNoetherian D) (test_noetherian B) (analyticChart D a h) n := by
  have := AnalyticEtale.finiteLimits (locallyNoetherian D)
  have := AnalyticEtale.baseChange_continuous (analyticChart D a h) (locallyNoetherian D)
    (test_noetherian B)
  have := AnalyticEtale.baseChange_preservesFiniteLimits (analyticChart D a h)
    (locallyNoetherian D) (test_noetherian B)
  let Q := AnalyticEtale.baseChange (analyticChart D a h) (test_noetherian B)
  let P := analyticFibre D (analyticChart D a h)
  have hP : (anEtale D ⋙ Q).IsContinuous X.smallEtaleTopology An :=
    Functor.isContinuous_comp (anEtale D) Q X.smallEtaleTopology
      (AnalyticEtale.topology D.space) An
  have : P.IsContinuous X.smallEtaleTopology An := hP
  have : PreservesFiniteLimits P := comp_preservesFiniteLimits (anEtale D) Q
  let R₁ := Bridge.inFirst (functionSpace B) (Scheme.Etale.forget (Spec (CommRingCat.of B.R)))
  let R₂ := Bridge.inSecond (functionSpace B) (Scheme.Etale.forget (Spec (CommRingCat.of B.R)))
  let F := smallEtaleBaseChange a
  let L := affinoidSite B hp
  have : PreservesFiniteLimits R₂ := Bridge.inSecond_finite
  have : (F ⋙ R₂).IsContinuous X.smallEtaleTopology L :=
    Functor.isContinuous_comp F R₂ X.smallEtaleTopology Et L
  have : PreservesFiniteLimits (F ⋙ R₂) := comp_preservesFiniteLimits F R₂
  let tX := etaleSiteTerminalIsTerminal X
  let tB := etaleSiteTerminalIsTerminal (Spec (CommRingCat.of B.R))
  let tA := AnalyticEtale.baseIsTerminal (test_noetherian B)
  let v := tB.isTerminalObj R₂ _
  let w := tX.isTerminalObj (F ⋙ R₂) _
  let M := fibreRelation D a h hp
  have hs : globalComparison D n ≫ analyticRestriction (locallyNoetherian D) (test_noetherian B)
      (analyticChart D a h) n = siteMap X.smallEtaleTopology An P tX tA n :=
    (siteMap_comp X.smallEtaleTopology (AnalyticEtale.topology D.space) An (F := anEtale D)
      (G := Q) (Iso.refl _) tX (AnalyticEtale.baseIsTerminal (locallyNoetherian D)) tA n).symm
  rw [hs, finiteEtaleMap_eq_siteMap]
  refine NatTrans.ext (funext fun A ↦ AddCommGrpCat.ext fun x ↦ ?_)
  let y : Sheaf.H.{2} ((constantSheaf L Ab₁).obj A) n :=
    (siteMap X.smallEtaleTopology L (F ⋙ R₂) tX v n).app A x
  have h₁ : restrictH.{2} An L R₁ n A y = (siteMap X.smallEtaleTopology An P tX tA n).app A x :=
    restrictH_siteMap tX tA v (M.sectionMap X.smallEtaleTopology An P R₁ (F ⋙ R₂)) w
      (M.sectionMap_restricts X.smallEtaleTopology An P R₁ (F ⋙ R₂) w) n A x
  have h₂ : restrictH.{2} Et L R₂ n A y = (siteMap X.smallEtaleTopology Et F tX tB n).app A x :=
    restrictH_siteMap_comp X.smallEtaleTopology Et L F R₂ tX tB v w n A x
  have h₃ := affinoidMap_restrict B hp n A y
  refine Eq.trans ?_ h₁
  refine Eq.trans ?_ h₃
  exact (affinoidComparison_apply B hp n A _).trans (congrArg (affinoidMap B hp n A) h₂.symm)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The square for the map `ProperBeta.algToAn`,
given the equality with its defining formula. -/
theorem algToAn_square (hp : IsPseudoUniformizer (p : B.R))
    (a : Spec (CommRingCat.of B.R) ⟶ X)
    (h : ∃ c : Pair.Hom (base K) B.pair, a ≫ s = sp c.toRingHom)
    (n : ℕ) (e : algToAn D n = globalComparison D n) :
    finiteEtaleMap a n ≫ affinoidComparison B hp n =
      algToAn D n ≫
        analyticRestriction (locallyNoetherian D) (test_noetherian B) (analyticChart D a h) n :=
  (globalComparison_square D hp a h n).trans
    (congrArg (fun k ↦ k ≫ analyticRestriction _ _ _ _) e.symm)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The square over `X`, computed in a scheme `Y` over
the same field: restriction along the composite with a morphism `f` from `X` to `Y`. -/
theorem globalComparison_chart_square (hp : IsPseudoUniformizer (p : B.R))
    (a : Spec (CommRingCat.of B.R) ⟶ X)
    (h : ∃ c : Pair.Hom (base K) B.pair, a ≫ s = sp c.toRingHom)
    [Geometry E] (f : X ⟶ Y) (hf : f ≫ t = s) (n : ℕ) :
    finiteEtaleMap f n ≫ finiteEtaleMap a n ≫ affinoidComparison B hp n =
      globalComparison E n ≫ analyticRestriction (locallyNoetherian E) (test_noetherian B)
        (analyticChart D a h ≫ D.map E f hf) n := by
  rw [analyticChart_comp D a h f hf, ← globalComparison_square E hp (a ≫ f)
    (bounded_comp a h f hf) n, ← Category.assoc]
  exact congrArg (· ≫ _) (finiteEtaleMap_comp a f n).symm

end Square

end Masullo.Complete.BettiLattices.FormalGluing
