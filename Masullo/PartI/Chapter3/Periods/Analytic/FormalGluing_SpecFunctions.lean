module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Functions
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Base
public import Masullo.Foundations.PrismaticSite.QCrystallineBase
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Abelian
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ConstantSheafInverseImage
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_SpecFunctions_Refinement
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift_Approximation
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-!
# Spectra of functions on the analytic étale site

Paper: Complete Theorem I.3.5.3.2 and Proposition I.3.5.3.3, pp. 103–104.
The spectrum of global functions takes values in all schemes. Restricting a big
étale sheaf along this functor and sheafifying gives the analytic sheaf.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open AlgebraicGeometry (Scheme Spec Etale)
open PreAdicSpace

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.extension

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The spectrum of the ring of global
functions on the source of each analytic étale map. -/
@[expose] def specFunctions (Y : AdicSpace.{0}) : AnalyticEtale Y ⥤ Scheme.{0} :=
  ((AnalyticEtale.toAdic Y).op ⋙ globalFunctions).rightOp ⋙ Scheme.Spec

/-- Forgetting the structure morphism for an affinoid gives the same functor. -/
theorem specFunctions_affinoid (D : Test) :
    specFunctions D.space = functionSpace D ⋙ Over.forget (Spec (CommRingCat.of D.R)) := rfl

section Cover
open Masullo.Complete.BettiLattices.ProperBeta
local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

private theorem small_cover (X : Scheme.{0}) :
    (Scheme.Etale.forget X ⋙ Over.forget X).IsCocontinuous X.smallEtaleTopology
      Scheme.etaleTopology := by
  have h : MorphismProperty.IsMultiplicative (@Etale.{0}) := inferInstance
  have : MorphismProperty.IsStableUnderComposition (@Etale.{0}) := h.toIsStableUnderComposition
  have := Scheme.locallyCoverDense_of_le (P := @Etale.{0}) (Q := @Etale.{0}) X le_rfl
  have : (Scheme.Etale.forget X).IsCocontinuous X.smallEtaleTopology
      (Scheme.etaleTopology.over X) := by
    change (Scheme.Etale.forget X).IsCocontinuous
      ((Scheme.Etale.forget X).restrictedTopology (Scheme.etaleTopology.over X)) _
    infer_instance
  exact isCocontinuous_comp _ _ _ (Scheme.etaleTopology.over X)

private def evaluationMap {B : Test} {X : AdicSpace.{0}} (i : B.space ⟶ X) :
    Spec (CommRingCat.of B.R) ⟶ Spec (globalFunctions.obj (op X)) :=
  Spec.map (globalFunctions.map i.op ≫ (testFunctions B).hom)

private theorem evaluation_structure {B D : Test} {X : AdicSpace.{0}}
    (i : B.space ⟶ X) (f : X ⟶ D.space) :
    evaluationMap i ≫ Spec.map ((testFunctions D).inv ≫ globalFunctions.map f.op) =
      sp ρ(i ≫ f) := by
  refine (AlgebraicGeometry.Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  rw [Category.assoc, ← Category.assoc (globalFunctions.map f.op), ← globalFunctions.map_comp,
    ← op_comp, testFunctions_naturality, Iso.inv_hom_id_assoc]

private theorem chart_lift (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
    (hp : IsPseudoUniformizer (p : D.R)) (x : D.space.obj)
    (R : Sieve (Spec (CommRingCat.of D.R))) (hR : R ∈ Scheme.etaleTopology _) :
    ∃ (E : Test) (a : E.space ⟶ D.space) (W : (Spec (CommRingCat.of D.R)).Etale)
      (l : Spec (CommRingCat.of E.R) ⟶ W.left), x ∈ Set.range a.hom.base ∧
      R W.hom ∧ l ≫ W.hom = sp ρ(a) := by
  let X := Spec (CommRingCat.of D.R)
  let U := Scheme.Etale.mk (𝟙 X)
  let F := Scheme.Etale.forget X ⋙ Over.forget X
  have : F.IsCocontinuous X.smallEtaleTopology Scheme.etaleTopology := small_cover X
  have hS := F.cover_lift X.smallEtaleTopology Scheme.etaleTopology (U := U) (S := R) hR
  let V := AnalyticEtale.base (test_noetherian D)
  let f : (functionSpace D).obj V ⟶ (Scheme.Etale.forget X).obj U :=
    Over.homMk ((functionSpace D).obj V).hom (Category.comp_id _)
  obtain ⟨T, hT, ht⟩ := functions_lift D hp f _ hS
  obtain ⟨Z, g, hg, y, rfl⟩ := (AnalyticEtale.mem_topology (test_noetherian D)).mp hT x
  obtain ⟨W, r, m, hr, -⟩ := ht g hg
  obtain ⟨E, b, -, ⟨w, rfl⟩, -⟩ := Local.near ((AnalyticEtale.toAdic D.space).obj Z).property
    isOpen_univ (Set.mem_univ y)
  let i : E.space ⟶ (AnalyticEtale.toAdic D.space).obj Z := ObjectProperty.homMk b
  refine ⟨E, i ≫ Z.π, W, evaluationMap i ≫ m.left, ⟨w, ?_⟩, ?_, ?_⟩
  · have e : (AnalyticEtale.toAdic D.space).map g = Z.π :=
      (Category.comp_id _).symm.trans (AnalyticEtale.w g)
    rw [e, comp_hom_base_apply]
    rfl
  · have e : r.left ≫ 𝟙 X = W.hom := MorphismProperty.Over.w r
    have e : r.left = W.hom := (Category.comp_id r.left).symm.trans e
    rw [← e]
    exact hr
  · have e : m.left ≫ W.hom = ((functionSpace D).obj Z).hom := Over.w m
    erw [Category.assoc, e]
    exact evaluation_structure i Z.π

private theorem evaluation_restrict {D V : Test} {X : AdicSpace.{0}}
    (v : V.space ⟶ D.space) (j : D.space ⟶ X) :
    Spec.map (testFunctions V).inv ≫ sp ρ(v) ≫ evaluationMap j =
      Spec.map (globalFunctions.map (v ≫ j).op) := by
  have e : sp ρ(v) ≫ evaluationMap j = evaluationMap (v ≫ j) := by
    refine (AlgebraicGeometry.Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    rw [Category.assoc, ← testFunctions_naturality, ← Category.assoc,
      ← globalFunctions.map_comp, ← op_comp]
  rw [e, evaluationMap, AlgebraicGeometry.Spec.map_comp, ← Category.assoc,
    ← AlgebraicGeometry.Spec.map_comp, Iso.hom_inv_id, AlgebraicGeometry.Spec.map_id,
    Category.id_comp]

private def asTest (T : TateChart.{0}) : Test where
  R := T.R
  pair := T.pair
  sheaf := T.sheaf

private theorem local_cover {Y : AdicSpace.{0}} (hY : Y.IsLocallyNoetherianAnalytic)
    (U : AnalyticEtale Y) (S : Sieve ((specFunctions Y).obj U))
    (hS : S ∈ Scheme.etaleTopology _) {L B D : Test}
    [IsTateRing L.R] [IsStronglyNoetherian L.R] [IsTateRing D.R] [IsStronglyNoetherian D.R]
    {p : ℕ} (hp : IsPseudoUniformizer (p : L.R)) (u : L.space ⟶ Y) (hu : IsOpenImmersion u.hom)
    (q : B.space ⟶ L.space) (hq : ρ(q).Etale) (i : D.space ⟶ B.space)
    (hi : ∃ (s : B.R) (e : Localization.Away s →+* D.R), DenseRange e ∧
      e.comp (algebraMap B.R (Localization.Away s)) = ρ(i))
    (hf : IsEtaleLocalDescription (i ≫ q)) (j : D.space ⟶ (AnalyticEtale.toAdic Y).obj U)
    (hj : i ≫ q ≫ u = j ≫ U.π) (x : D.space.obj) :
    ∃ (Z : AnalyticEtale Y) (g : Z ⟶ U), S ((specFunctions Y).map g) ∧
      j.hom.base x ∈ Set.range ((AnalyticEtale.toAdic Y).map g).hom.base := by
  obtain ⟨E, a, W, l, ⟨t, rfl⟩, hW, hl⟩ := chart_lift D (pseudo_pull hp (i ≫ q)) x
    (S.pullback (evaluationMap j)) (Scheme.etaleTopology.pullback_stable _ hS)
  obtain ⟨V, v, m, hv, ⟨w, hw⟩, hm⟩ := refine_section q i hp hq hi hf a t W.hom W.prop l hl
  have he : IsEtaleLocalDescription ((v ≫ j) ≫ U.π) := by
    rw [Category.assoc, ← hj, ← Category.assoc i, ← Category.assoc v]
    exact hv.comp_isOpenImmersion u hY.isAnalytic
  let Z := AnalyticEtale.mk _ he
  refine ⟨Z, AnalyticEtale.homMk (v ≫ j) rfl, ?_, w, ?_⟩
  · change S (Spec.map (globalFunctions.map (v ≫ j).op))
    rw [← evaluation_restrict, ← hm, Category.assoc m]
    exact S.downward_closed (S.downward_closed hW m) _
  · exact congrArg j.hom.base hw

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every big étale covering sieve
on the spectrum of functions lifts to an analytic étale covering sieve. -/
theorem specFunctions_cocontinuous {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {Y : AdicSpace.{0}} (hY : Y.IsLocallyNoetherianAnalytic)
    (u : Y ⟶ (ground c.C).space) :
    (specFunctions Y).IsCocontinuous (AnalyticEtale.topology Y) Scheme.etaleTopology where
  cover_lift {U S} hS := by
    refine (AnalyticEtale.mem_topology hY).mpr fun x ↦ ?_
    obtain ⟨L, B, D, a, q, i, j, y, hL, -, hD, ha, hq, hi, hd, rfl, hj⟩ :=
      AnalyticLocalRoots.exists_strong_chart hY U x
    have hp : IsPseudoUniformizer (p.val : (ground c.C).R) := by
      change IsPseudoUniformizer (p.val : c.C)
      rw [isPseudoUniformizer_iff_norm_lt_one, ← map_natCast (algebraMap ℚ_[p.val] c.C),
        norm_algebraMap']
      exact ⟨(map_ne_zero _).mpr (Nat.cast_ne_zero.mpr p.property.ne_zero), Padic.norm_p_lt_one⟩
    have : IsTateRing (asTest L).R := L.tate
    have : IsStronglyNoetherian (asTest L).R := hL
    have : IsTateRing (asTest D).R := D.tate
    have : IsStronglyNoetherian (asTest D).R := hD
    exact local_cover (L := asTest L) (B := asTest B) (D := asTest D) hY U S hS
      (pseudo_pull hp (a ≫ u)) a ha q (Pair.Hom.IsFiniteEtale.etale hq) i hd
      ((IsEtaleLocalDescription.of_isFiniteEtale hq.geom).isOpenImmersion_comp i) j hj y

end Cover

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "BigÉt" => (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1))

section Sheaves

private theorem restricted_unit_iso {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
    [G.IsCocontinuous J K] (P : Dᵒᵖ ⥤ Ab₁) :
    IsIso ((presheafToSheaf J Ab₁).map (Functor.whiskerLeft G.op (toSheafify K P))) := by
  let e : (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ Ab₁).obj G.op ⋙ presheafToSheaf J Ab₁ ≅
      presheafToSheaf K Ab₁ ⋙ G.sheafPullbackCocontinuous Ab₁ J K :=
    Adjunction.leftAdjointUniq
      (((G.op.ranAdjunction Ab₁).comp (sheafificationAdjunction J Ab₁)).ofNatIsoRight
        (G.sheafPushforwardCocontinuousCompSheafToPresheafIso Ab₁ J K).symm)
      ((sheafificationAdjunction K Ab₁).comp (G.sheafAdjunctionPullbackCocontinuous Ab₁ J K))
  have : IsIso ((presheafToSheaf K Ab₁).map ((sheafificationAdjunction K Ab₁).unit.app P)) :=
    inferInstance
  exact (NatIso.isIso_map_iff e ((sheafificationAdjunction K Ab₁).unit.app P)).mpr
    (inferInstanceAs (IsIso ((G.sheafPullbackCocontinuous Ab₁ J K).map
      ((presheafToSheaf K Ab₁).map ((sheafificationAdjunction K Ab₁).unit.app P)))))

variable (Y : AdicSpace.{0})
local notation "J" => AnalyticEtale.topology Y
local notation "G" => specFunctions Y

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restrict a big étale abelian sheaf
to spectra of analytic functions, then sheafify on the analytic étale site. -/
@[expose] def specFunctionsPullback : Sheaf BigÉt Ab₁ ⥤ Sheaf J Ab₁ :=
  (G).sheafPullbackCocontinuous Ab₁ J BigÉt

instance specFunctionsPullback_limits : PreservesFiniteLimits (specFunctionsPullback Y) :=
  Functor.preservesFiniteLimits_sheafPullbackCocontinuous _ _ _ _

instance specFunctionsPullback_additive : (specFunctionsPullback Y).Additive :=
  (specFunctionsPullback Y).additive_of_preserves_binary_products

variable [(specFunctions Y).IsCocontinuous (AnalyticEtale.topology Y) Scheme.etaleTopology]

instance specFunctionsPullback_colimits : PreservesFiniteColimits (specFunctionsPullback Y) :=
  Functor.preservesFiniteColimits_sheafPullbackCocontinuous _ _ _ _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Sheafifying the restricted unit
identifies the analytic constant sheaf with the pullback of the big constant sheaf. -/
def specFunctionsConstant : constantSheaf J Ab₁ ≅
    constantSheaf BigÉt Ab₁ ⋙ specFunctionsPullback Y :=
  NatIso.ofComponents (fun A ↦
    @asIso _ _ _ _ _ (restricted_unit_iso J BigÉt (G) ((Functor.const _).obj A))) (by
    intro A B f
    let R := (Functor.whiskeringLeft _ _ Ab₁).obj (G).op ⋙ presheafToSheaf J Ab₁
    exact (Functor.whiskerRight (toSheafification BigÉt Ab₁) R).naturality
      ((Functor.const _).map f))

/-- The section indexed by a coefficient is sent to the corresponding section
on the spectrum of functions, followed by analytic sheafification. -/
theorem specFunctionsConstant_section (A : Ab₁) (U : AnalyticEtale Y) :
    Stacks.ConstantSheaf.constantSheafSection J Ab₁ A U ≫
      ((specFunctionsConstant Y).hom.app A).hom.app (op U) =
    Stacks.ConstantSheaf.constantSheafSection BigÉt Ab₁ A ((G).obj U) ≫
      (toSheafify J ((G).op ⋙ ((constantSheaf BigÉt Ab₁).obj A).obj)).app (op U) :=
  NatTrans.congr_app (toSheafify_naturality J
    (Functor.whiskerLeft (G).op (toSheafify BigÉt ((Functor.const _).obj A)))).symm (op U)

end Sheaves

section Charts
variable {X Y : AdicSpace.{0}}

/-- Postcomposition of analytic étale objects with an open chart. -/
@[expose] def specFunctionsChart (hY : Y.IsLocallyNoetherianAnalytic) (i : X ⟶ Y)
    [IsOpenImmersion i.hom] : AnalyticEtale X ⥤ AnalyticEtale Y where
  obj U := AnalyticEtale.mk (U.π ≫ i) (U.etale.comp_isOpenImmersion i hY.isAnalytic)
  map {U V} f := AnalyticEtale.homMk ((AnalyticEtale.toAdic X).map f) (by
    change (AnalyticEtale.toAdic X).map f ≫ V.π ≫ i = U.π ≫ i
    rw [← Category.assoc, AnalyticEtale.w])
  map_id U := (AnalyticEtale.toAdic Y).map_injective ((AnalyticEtale.toAdic X).map_id U)
  map_comp f g := (AnalyticEtale.toAdic Y).map_injective ((AnalyticEtale.toAdic X).map_comp f g)

variable (i : X ⟶ Y) [IsOpenImmersion i.hom]

/-- Restriction to an open chart does not change the source or its functions. -/
theorem specFunctions_openChart (hY : Y.IsLocallyNoetherianAnalytic) :
    specFunctionsChart hY i ⋙ specFunctions Y = specFunctions X := rfl

private def chartEmbedding (hY : Y.IsLocallyNoetherianAnalytic) :
    (specFunctionsChart hY i).FullyFaithful where
  preimage {U V} g := AnalyticEtale.homMk ((AnalyticEtale.toAdic Y).map g) (by
    apply (cancel_mono i).mp
    exact (Category.assoc _ _ _).trans (AnalyticEtale.w g))
  map_preimage g := (AnalyticEtale.toAdic Y).map_injective rfl
  preimage_map g := (AnalyticEtale.toAdic X).map_injective rfl

private def chartLift (hY : Y.IsLocallyNoetherianAnalytic) {U : AnalyticEtale X}
    {V : AnalyticEtale Y} (g : V ⟶ (specFunctionsChart hY i).obj U) :
    Σ W, (specFunctionsChart hY i).obj W ≅ V := by
  let a : (AnalyticEtale.toAdic Y).obj V ⟶ X := (AnalyticEtale.toAdic Y).map g ≫ U.π
  have e : a ≫ i = V.π := (Category.assoc _ _ _).trans (AnalyticEtale.w g)
  have ha : IsEtaleLocalDescription a := etale_cancel hY (e.symm ▸ V.etale)
    (.of_isOpenImmersion i hY.isAnalytic)
  refine ⟨AnalyticEtale.mk a ha, ?_⟩
  exact ObjectProperty.isoMk (etaleObjects Y)
    (Over.isoMk (Iso.refl _) ((Category.id_comp V.π).trans e.symm))

/-- Open charts preserve coverings and compatible families. -/
theorem specFunctionsChart_continuous (hY : Y.IsLocallyNoetherianAnalytic) :
    (specFunctionsChart hY i).IsContinuous (AnalyticEtale.topology X) (AnalyticEtale.topology Y) := by
  have := (chartEmbedding i hY).full
  have := (chartEmbedding i hY).faithful
  apply Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed _ (specFunctionsChart hY i) (chartLift i hY))
  constructor
  intro U S hS
  refine (AnalyticEtale.mem_topology hY).mpr fun x ↦ ?_
  obtain ⟨V, g, hg, hx⟩ := (AnalyticEtale.mem_topology (hY.of_isOpenImmersion i)).mp hS x
  exact ⟨_, (specFunctionsChart hY i).map g, S.image_mem_functorPushforward _ hg, hx⟩

/-- A covering over a chart lifts to a covering in the chart. -/
theorem specFunctionsChart_cocontinuous (hY : Y.IsLocallyNoetherianAnalytic) :
    (specFunctionsChart hY i).IsCocontinuous (AnalyticEtale.topology X) (AnalyticEtale.topology Y) where
  cover_lift {U S} hS := by
    refine (AnalyticEtale.mem_topology (hY.of_isOpenImmersion i)).mpr fun x ↦ ?_
    obtain ⟨V, g, hg, y, hy⟩ := (AnalyticEtale.mem_topology hY).mp hS x
    let W := (chartLift i hY g).1
    let e : (specFunctionsChart hY i).obj W ≅ V := (chartLift i hY g).2
    let f := (chartEmbedding i hY).preimage (e.hom ≫ g)
    have hf : (specFunctionsChart hY i).map f = e.hom ≫ g := (chartEmbedding i hY).map_preimage _
    refine ⟨W, f, ?_, ((AnalyticEtale.toAdic Y).map e.inv).hom.base y, ?_⟩
    · change S ((specFunctionsChart hY i).map f)
      rw [hf]
      exact S.downward_closed hg _
    · have h := congrArg (AnalyticEtale.toAdic Y).map
        ((congrArg (e.inv ≫ ·) hf).trans (e.inv_hom_id_assoc g))
      rw [Functor.map_comp] at h
      exact (congrArg (fun k ↦ k.hom.base y) h).trans hy

attribute [local instance] specFunctionsChart_continuous specFunctionsChart_cocontinuous

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Analytic pullback on a chart
is the restriction of analytic pullback on the entire space. -/
def specFunctionsRestrict (hY : Y.IsLocallyNoetherianAnalytic) :
    specFunctionsPullback X ≅ specFunctionsPullback Y ⋙
      (specFunctionsChart hY i).sheafPushforwardContinuous Ab₁
        (AnalyticEtale.topology X) (AnalyticEtale.topology Y) :=
  Functor.isoWhiskerLeft (sheafToPresheaf BigÉt Ab₁ ⋙
    (Functor.whiskeringLeft _ _ Ab₁).obj (specFunctions Y).op)
    ((specFunctionsChart hY i).pushforwardContinuousSheafificationCompatibility Ab₁
      (AnalyticEtale.topology X) (AnalyticEtale.topology Y))

/-- The chart comparison respects the sheafification unit. -/
theorem specFunctionsRestrict_unit (hY : Y.IsLocallyNoetherianAnalytic)
    (F : Sheaf BigÉt Ab₁) :
    toSheafify (AnalyticEtale.topology X) ((specFunctions X).op ⋙ F.obj) ≫
      ((specFunctionsRestrict i hY).hom.app F).hom =
    Functor.whiskerLeft (specFunctionsChart hY i).op
      (toSheafify (AnalyticEtale.topology Y) ((specFunctions Y).op ⋙ F.obj)) :=
  (specFunctionsChart hY i).toSheafify_pullbackSheafificationCompatibility Ab₁
    (AnalyticEtale.topology X) (AnalyticEtale.topology Y) ((specFunctions Y).op ⋙ F.obj)

end Charts
end Masullo.Complete.BettiLattices.FormalGluing
