module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Local
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Agree
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Affinoid
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Comparison

/-!
# Analytification and functions on an affinoid

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Let `X` be a scheme over a complete field and `B`
a strongly noetherian Tate pair with a morphism from its spectrum to `X`. An étale scheme over `X`
gives an étale space over the adic spectrum of `B`, by analytification and change of base, and an
étale scheme over the spectrum of `B`. Morphisms to these two objects are related by agreement of
the resulting morphisms to the étale scheme over `X`. The relation is natural, it holds locally and
it determines the morphism to the étale scheme locally.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
  TauCeti.ValuationSpectrum
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open PreAdicSpace Stacks.EtaleCohomology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} (D : SchemeCover s) [Geometry D]
  {B : Test} [IsTateRing B.R] [IsStronglyNoetherian B.R]
  (a : Spec (CommRingCat.of B.R) ⟶ X)

/-- The étale space over the adic spectrum given by an étale scheme over `X`. -/
@[expose] def analyticFibre (q : B.space ⟶ D.space) : X.Etale ⥤ AnalyticEtale B.space :=
  anEtale D ⋙ AnalyticEtale.baseChange q (test_noetherian B)

/-- The projection of the étale space to the analytification of the étale scheme. -/
def fibreProjection (q : B.space ⟶ D.space) (U : X.Etale) :
    (AnalyticEtale.toAdic B.space).obj ((analyticFibre D q).obj U) ⟶ (etaleCover D U).space :=
  AnalyticEtale.proj q (test_noetherian B) ((anEtale D).obj U)

theorem fibreProjection_square (q : B.space ⟶ D.space) (U : X.Etale) :
    ((analyticFibre D q).obj U).π ≫ q = fibreProjection D q U ≫ anProjection D U :=
  (AnalyticEtale.changeSquare q (test_noetherian B) ((anEtale D).obj U)).w

theorem fibreProjection_natural (q : B.space ⟶ D.space) {U V : X.Etale} (f : U ⟶ V) :
    (AnalyticEtale.toAdic B.space).map ((analyticFibre D q).map f) ≫ fibreProjection D q V =
      fibreProjection D q U ≫ anMap D f :=
  AnalyticEtale.baseChange_proj q (test_noetherian B) ((anEtale D).map f)

/-- A morphism to the étale space agrees with a morphism to the étale scheme over the spectrum if
the resulting morphisms to the étale scheme over `X` agree. -/
@[expose] def FibreAgrees (q : B.space ⟶ D.space) {U : X.Etale} {V : AnalyticEtale B.space}
    (g : V ⟶ (analyticFibre D q).obj U)
    (l : (functionSpace B).obj V ⟶ (Scheme.Etale.forget _).obj ((smallEtaleBaseChange a).obj U)) :
    Prop :=
  Agrees (etaleCover D U) ((AnalyticEtale.toAdic _).map g ≫ fibreProjection D q U)
    (l.left ≫ pullback.fst U.hom a)

namespace FibreAgrees
variable {D a} {q : B.space ⟶ D.space} {U U' : X.Etale} {V W : AnalyticEtale B.space}
  {g : V ⟶ (analyticFibre D q).obj U}
  {l l' : (functionSpace B).obj V ⟶
    (Scheme.Etale.forget _).obj ((smallEtaleBaseChange a).obj U)}

theorem pre (h : FibreAgrees D a q g l) (b : W ⟶ V) :
    FibreAgrees D a q (b ≫ g) ((functionSpace B).map b ≫ l) := by
  have := h.pull ((AnalyticEtale.toAdic _).map b)
  unfold FibreAgrees
  rw [Functor.map_comp, Category.assoc]
  exact this

theorem post (h : FibreAgrees D a q g l) (f : U ⟶ U') :
    FibreAgrees D a q (g ≫ (analyticFibre D q).map f)
      (l ≫ (Scheme.Etale.forget _).map ((smallEtaleBaseChange a).map f)) := by
  have hf : f.left ≫ U'.hom ≫ s = U.hom ≫ s := by
    rw [← Category.assoc, MorphismProperty.Over.w f]
  have := Agrees.post (E := etaleCover D U') h f.left hf
  unfold FibreAgrees
  rw [Functor.map_comp, Category.assoc, fibreProjection_natural]
  have e : (l ≫ (Scheme.Etale.forget _).map ((smallEtaleBaseChange a).map f)).left ≫
      pullback.fst U'.hom a = (l.left ≫ pullback.fst U.hom a) ≫ f.left := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (l.left ≫ ·) (pullback.lift_fst _ _ _)
  have e₁ : (AnalyticEtale.toAdic B.space).map g ≫ fibreProjection D q U ≫ anMap D f =
      ((AnalyticEtale.toAdic B.space).map g ≫ fibreProjection D q U) ≫
        (etaleCover D U).map (etaleCover D U') f.left hf := (Category.assoc _ _ _).symm
  exact e₁ ▸ e ▸ this

theorem left_ext (h : l.left ≫ pullback.fst U.hom a = l'.left ≫ pullback.fst U.hom a) :
    l = l' := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext h
  exact (Over.w l).trans (Over.w l').symm

theorem unique (h : FibreAgrees D a q g l) (h' : FibreAgrees D a q g l') :
    ∃ S ∈ AnalyticEtale.topology B.space V, ∀ ⦃W : AnalyticEtale B.space⦄ (b : W ⟶ V), S b →
      (functionSpace B).map b ≫ l = (functionSpace B).map b ≫ l' := by
  refine ⟨{ arrows := fun W b ↦ (functionSpace B).map b ≫ l = (functionSpace B).map b ≫ l'
            downward_closed := fun {_ _ b} hb c ↦ by
              rw [Functor.map_comp, Category.assoc, Category.assoc, hb] }, ?_, fun _ _ hb ↦ hb⟩
  refine (AnalyticEtale.mem_topology (test_noetherian B)).mpr fun x ↦ ?_
  obtain ⟨C, c, hc, hx, e⟩ := Agrees.unique h h' x
  let W := AnalyticEtale.mk (c ≫ V.π) (V.etale.isOpenImmersion_comp c)
  refine ⟨W, AnalyticEtale.homMk c rfl, left_ext ?_, hx⟩
  exact (Category.assoc _ _ _).trans (e.trans (Category.assoc _ _ _).symm)

end FibreAgrees

/-- Near each point a morphism to the étale space agrees with a morphism to the étale scheme over
the spectrum. -/
theorem fibreAgrees_exists
    (h : ∃ c : Pair.Hom (base K) B.pair, a ≫ s = sp c.toRingHom)
    (U : X.Etale)
    (x : ((AnalyticEtale.toAdic B.space).obj ((analyticFibre D (analyticChart D a h)).obj U)).obj) :
    ∃ (V : AnalyticEtale B.space) (g : V ⟶ (analyticFibre D (analyticChart D a h)).obj U)
      (l : (functionSpace B).obj V ⟶
        (Scheme.Etale.forget _).obj ((smallEtaleBaseChange a).obj U)),
      FibreAgrees D a (analyticChart D a h) g l ∧
        x ∈ Set.range ((AnalyticEtale.toAdic B.space).map g).hom.base := by
  let q := analyticChart D a h
  let F := (analyticFibre D q).obj U
  obtain ⟨C, b, l₀, hb, ⟨y, rfl⟩, h₀⟩ := agrees_exists (etaleCover D U) (fibreProjection D q U) x
  have h₁ := h₀.post (E := D) U.hom rfl
  have h₂ := (analyticChart_agrees D a h).pull (b ≫ F.π)
  have e : (b ≫ fibreProjection D q U) ≫ (etaleCover D U).map D U.hom rfl = (b ≫ F.π) ≫ q :=
    (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (fibreProjection_square D q U).symm).trans
      (Category.assoc _ _ _).symm)
  rw [e] at h₁
  obtain ⟨P, c, hc, ⟨z, rfl⟩, e'⟩ := h₁.unique h₂ y
  let W := AnalyticEtale.mk (c ≫ b ≫ F.π)
    ((F.etale.isOpenImmersion_comp b).isOpenImmersion_comp c)
  have e₂ : (Spec.map (globalFunctions.map c.op) ≫ l₀) ≫ U.hom =
      ((functionSpace B).obj W).hom ≫ a := by
    refine (Category.assoc _ _ _).trans (e'.trans ?_)
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) ?_)
    rw [← AlgebraicGeometry.Spec.map_comp, ← AlgebraicGeometry.Spec.map_comp]
    refine congrArg Spec.map ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
    exact (globalFunctions.map_comp _ _).symm
  refine ⟨W, AnalyticEtale.homMk (c ≫ b) (Category.assoc _ _ _),
    Over.homMk (pullback.lift _ _ e₂) (pullback.lift_snd _ _ _), ?_, z, ?_⟩
  · have h₃ := h₀.pull c
    have e₃ : pullback.lift _ _ e₂ ≫ pullback.fst U.hom a = _ := pullback.lift_fst _ _ e₂
    unfold FibreAgrees
    erw [e₃, Category.assoc]
    exact h₃
  · exact comp_base_apply _ _ _

section Joined
variable {p : ℕ}

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Agreement, as a relation between morphisms in
the site joining the étale spaces over the adic spectrum and the étale schemes over the
spectrum. -/
def fibreRelation
    (h : ∃ c : Pair.Hom (base K) B.pair, a ≫ s = sp c.toRingHom)
    (hp : IsPseudoUniformizer (p : B.R)) : LocalRelation (affinoidSite B hp)
    (analyticFibre D (analyticChart D a h) ⋙
      Bridge.inFirst (functionSpace B) (Scheme.Etale.forget _))
    (smallEtaleBaseChange a ⋙ Bridge.inSecond (functionSpace B) (Scheme.Etale.forget _)) where
  rel {U z} := match z with
    | .first _ => fun g l ↦ FibreAgrees D a (analyticChart D a h) g l
    | .second _ => fun g _ ↦ g.elim
  pre {U z z' g l} hg b := by
    rcases z with V | V
    · rcases z' with W | W
      · exact FibreAgrees.pre hg b
      · exact b.elim
    · exact g.elim
  post {U U' z g l} hg f := by
    rcases z with V | V
    · exact FibreAgrees.post hg f
    · exact g.elim
  exist U := by
    let F := (analyticFibre D (analyticChart D a h)).obj U
    refine ⟨{ arrows := fun z ↦ match z with
                | .first V => fun g ↦ ∃ l, FibreAgrees D a (analyticChart D a h) (V := V) g l
                | .second _ => fun g ↦ g.elim
              downward_closed := ?_ }, ?_, ?_⟩
    · rintro (V | V) (W | W) g hg b
      · obtain ⟨l, hl⟩ := hg
        exact ⟨_, FibreAgrees.pre hl b⟩
      · exact b.elim
      · exact g.elim
      · exact g.elim
    · refine (Bridge.mem_first (functions_lift B hp) (x := F) _).mpr
        ((AnalyticEtale.mem_topology (test_noetherian B)).mpr fun x ↦ ?_)
      obtain ⟨V, g, l, hl, hx⟩ := fibreAgrees_exists D a h U x
      exact ⟨V, g, ⟨l, hl⟩, hx⟩
    · rintro (V | V) g hg
      · exact hg
      · exact g.elim
  unique {U z g l l'} hl hl' := by
    rcases z with V | V
    · obtain ⟨S, hS, e⟩ := FibreAgrees.unique hl hl'
      refine ⟨S.functorPushforward (Bridge.inFirst _ _), ?_, ?_⟩
      · refine (Bridge.mem_first (functions_lift B hp) (x := V) _).mpr
          (GrothendieckTopology.superset_covering _ ?_ hS)
        exact fun W b hb ↦ Sieve.image_mem_functorPushforward _ _ hb
      · rintro W b ⟨W', b', c, hb', rfl⟩
        have e' : (Bridge.inFirst (functionSpace B) (Scheme.Etale.forget _)).map b' ≫ l =
          (Bridge.inFirst (functionSpace B) (Scheme.Etale.forget _)).map b' ≫ l' := e b' hb'
        exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) e').trans (Category.assoc _ _ _).symm)
    · exact g.elim

end Joined

end Masullo.Complete.BettiLattices.FormalGluing
