module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Induced
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Adams
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# Continuous forms on the Adams pullback

Complete, Theorem II.3.8.3.1, pp. 211–212 (TeX 17346–17385).

For `X` over `A₀ = A/I` the formal scheme `X_p^(1) = adamsOver p N f` is the `p`-completed base
change of `X` along the Adams residue map `σ_p : A₀ → C`. Every étale chart `U → X` induces the
formal étale chart `U_p^(1) → X_p^(1)`. For `U = Spec R` the sections of `Ω̂^j` on `U_p^(1)` are
`(C ⊗_{A₀, σ_p} ⋀^j Ω_{R/A₀})^`, compatibly with restriction. No trivialization of forms is used,
and no formal étale chart of `X_p^(1)` is assumed to be of this kind.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.ADIV Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open Masullo.ADIV.PrimeComparison.Prismatic
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G)

local notation "A₀" => A ⧸ G.I
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "Ip" => Ideal.span {(p.val : C)}

/-- The residue ring of the completed prism as an algebra over `A₀` through the Adams residue
map `σ_p`. -/
@[expose, instance_reducible] def adamsAlgebra : Algebra A₀ C := (completedResidue G p).toAlgebra

theorem adamsAlgebra_map :
    letI := adamsAlgebra p N
    algebraMap A₀ C = completedResidue G p := by rfl

section Charts

variable {U V X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

theorem adamsOver_eq :
    letI := adamsAlgebra p N
    adamsOver p N f = completionOver (completedBP p N) f := by rfl

theorem adamsMap_eq (a : U ⟶ X) :
    letI := adamsAlgebra p N
    adamsMap a p N f = completionHom (completedBP p N) (g := f) a rfl := by rfl

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The formal étale chart `U_p^(1)` of the Adams
pullback of `X` induced by an étale chart `U → X`. -/
@[expose] def adamsChart (a : U ⟶ X) [Etale a] : FormalEt (adamsOver p N f) where
  obj := adamsOver p N (a ≫ f)
  hom := adamsMap a p N f
  etale n :=
    letI := adamsAlgebra p N
    completionHom_etale (completedBP p N) (g := f) a rfl n

/-- The map `V_p^(1) → U_p^(1)` induced by a map of étale charts of `X`. -/
@[expose] def adamsChartMap (a : U ⟶ X) (b : V ⟶ X) [Etale a] [Etale b] (r : V ⟶ U)
    (w : r ≫ a = b) : adamsChart p N f b ⟶ adamsChart p N f a :=
  letI := adamsAlgebra p N
  inducedChartMap (completedBP p N) f a b r w

end Charts

section Site

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- The étale map of an affine étale chart. -/
@[expose] def chartHom (U : X.AffineEtale) : Spec U.left.unop ⟶ X := U.hom

theorem chartHom_etale (U : X.AffineEtale) : Etale (chartHom U) := U.prop

/-- The map of spectra of a map of affine étale charts. -/
@[expose] def chartSpec {U V : X.AffineEtale} (r : U ⟶ V) : Spec U.left.unop ⟶ Spec V.left.unop :=
  Spec.map r.left.unop

theorem chartSpec_hom {U V : X.AffineEtale} (r : U ⟶ V) :
    chartSpec r ≫ chartHom V = chartHom U := CostructuredArrow.w r.hom

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The functor `U ↦ U_p^(1)` from the affine étale
charts of `X` to the formal étale charts of its Adams pullback. -/
@[expose] def adamsCharts : X.AffineEtale ⥤ FormalEt (adamsOver p N f) where
  obj U :=
    have := chartHom_etale U
    adamsChart p N f (chartHom U)
  map {U V} r :=
    have := chartHom_etale U
    have := chartHom_etale V
    adamsChartMap p N f (chartHom V) (chartHom U) (chartSpec r) (chartSpec_hom r)
  map_id U := by
    let := adamsAlgebra p N
    apply FormalEt.Hom.ext
    refine Eq.trans (congrArg (completionFunctor (completedBP p N) A₀).map ?_)
      ((completionFunctor (completedBP p N) A₀).map_id (Over.mk (chartHom U ≫ f)))
    exact Over.OverMorphism.ext (Spec.map_id _)
  map_comp {U V W} r s := by
    let := adamsAlgebra p N
    apply FormalEt.Hom.ext
    refine Eq.trans (congrArg (completionFunctor (completedBP p N) A₀).map ?_)
      ((completionFunctor (completedBP p N) A₀).map_comp
        (Over.homMk (U := Over.mk (chartHom U ≫ f)) (V := Over.mk (chartHom V ≫ f)) (chartSpec r)
          (by change chartSpec r ≫ chartHom V ≫ f = _
              rw [← Category.assoc, chartSpec_hom]; rfl))
        (Over.homMk (U := Over.mk (chartHom V ≫ f)) (V := Over.mk (chartHom W ≫ f)) (chartSpec s)
          (by change chartSpec s ≫ chartHom W ≫ f = _
              rw [← Category.assoc, chartSpec_hom]; rfl)))
    exact Over.OverMorphism.ext (Spec.map_comp s.left.unop r.left.unop)

/-- The algebra of an affine étale chart over the base of `X`. -/
@[expose] def chartRing {k : Type u} [CommRing k] (f : X ⟶ Spec (CommRingCat.of k))
    (U : X.AffineEtale) : CommAlgCat.{u} k :=
  letI := (Spec.preimage (chartHom U ≫ f)).hom.toAlgebra
  CommAlgCat.of k U.left.unop

/-- The presentation of an affine étale chart by its algebra. -/
@[expose] def chartPoint {k : Type u} [CommRing k] (f : X ⟶ Spec (CommRingCat.of k))
    (U : X.AffineEtale) : AffinePoint (chartHom U ≫ f) :=
  ⟨chartRing f U, 𝟙 (Spec U.left.unop), (Category.id_comp _).trans (Spec.map_preimage _).symm⟩

theorem chartPoint_isIso {k : Type u} [CommRing k] (f : X ⟶ Spec (CommRingCat.of k))
    (U : X.AffineEtale) : IsIso (chartPoint f U).map :=
  inferInstanceAs (IsIso (𝟙 (Spec U.left.unop)))

/-- Restriction of functions between affine étale charts. -/
@[expose] def chartRingMap {k : Type u} [CommRing k] (f : X ⟶ Spec (CommRingCat.of k))
    {U V : X.AffineEtale} (r : U ⟶ V) : chartRing f V →ₐ[k] chartRing f U :=
  { r.left.unop.hom with
    commutes' := fun c => by
      have e : Spec.preimage (chartHom V ≫ f) ≫ r.left.unop = Spec.preimage (chartHom U ≫ f) := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← chartSpec_hom r]
        exact (Category.assoc _ _ _).symm
      exact ConcreteCategory.congr_hom e c }

theorem chartRingMap_spec {k : Type u} [CommRing k] (f : X ⟶ Spec (CommRingCat.of k))
    {U V : X.AffineEtale} (r : U ⟶ V) :
    specMap (chartRingMap f r) ≫ (chartPoint f V).map = (chartPoint f U).map ≫ chartSpec r :=
  (Category.comp_id (chartSpec r)).trans (Category.id_comp (chartSpec r)).symm

/-- The algebras of the affine étale charts of `X`. The body agrees with that of `etaleRings`,
which is not exposed. -/
@[expose] def chartRings {k : Type u} [CommRing k] (f : X ⟶ Spec (CommRingCat.of k)) :
    X.AffineEtaleᵒᵖ ⥤ CommAlgCat.{u} k where
  obj U := chartRing f U.unop
  map {U V} r := CommAlgCat.ofHom (X := chartRing f U.unop) (Y := chartRing f V.unop)
    (chartRingMap f r.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The algebra of an affine étale chart of a smooth scheme is smooth. -/
theorem chartRing_smooth {k : Type u} [CommRing k] (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f]
    (U : X.AffineEtale) : Algebra.Smooth k (chartRing f U) := by
  have := chartHom_etale U
  have h : Smooth (Spec.map (Spec.preimage (chartHom U ≫ f))) := by
    rw [Spec.map_preimage]
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at h
  exact RingHom.smooth_algebraMap.mp h

end Site

section Comparison

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (j : ℕ)

/-- The completed base change along `σ_p` of the relative `j`-forms on the affine étale charts of
`X`, with its restriction maps. This is `twistedForms` without the power of the conormal line. -/
@[expose] def adamsForms : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} C :=
  letI := adamsAlgebra p N
  { obj := fun U => ModuleCat.of C (AdicCompletion Ip
      (C ⊗[A₀] (⋀[(chartRings f).obj U]^j (KaehlerDifferential A₀ ((chartRings f).obj U)))))
    map := fun r => ModuleCat.ofHom (restrict ((chartRings f).map r).hom j Ip)
    map_id := by
      intro U
      rw [(chartRings f).map_id, CommAlgCat.hom_id, restrict_id]
      rfl
    map_comp := by
      intro U V W r s
      rw [(chartRings f).map_comp, CommAlgCat.hom_comp, restrict_comp]
      rfl }

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The sections of `Ω̂^j` on the induced chart
`U_p^(1)` with `U = Spec R` are the completed base change `(C ⊗_{A₀, σ_p} ⋀^j Ω_{R/A₀})^`. -/
def adamsSections (U : X.AffineEtale) : (adamsForms p N f j).obj (op U) ≃ₗ[C]
    (omegaHat (adamsOver p N f) j).obj.obj (op ((adamsCharts p N f).obj U)) :=
  letI := adamsAlgebra p N
  have := chartHom_etale U
  have := chartPoint_isIso f U
  omegaHatInduced (completedBP p N) j f (chartHom U) (chartPoint f U)

/-- At precision `p^(n+1)` the section of `c ⊗ ω` is `c` times the pullback of `ω` to
`C/p^(n+1) ⊗_{A₀, σ_p} R`. -/
theorem adamsSections_of (U : X.AffineEtale)
    (z : letI := adamsAlgebra p N
      C ⊗[A₀] (⋀[chartRing f U]^j (KaehlerDifferential A₀ (chartRing f U)))) (n : ℕ) :
    letI := adamsAlgebra p N
    have := chartPoint_isIso f U
    (omegaHatEval j ((adamsCharts p N f).obj U) (inducedPresentation (completedBP p N)
      (chartPoint f U)) (adamsSections p N f j U (AdicCompletion.of Ip _ z))).val n =
        levelComparison (k := A₀) (Ip ^ (n + 1)) (chartRing f U) j z :=
  letI := adamsAlgebra p N
  have := chartHom_etale U
  have := chartPoint_isIso f U
  omegaHatInduced_of (completedBP p N) j f (chartHom U) (chartPoint f U) z n

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The restriction rule of `Ω̂^j` between the
charts `V_p^(1)` and `U_p^(1)` is the completed base change of the restriction of forms. -/
theorem adamsSections_map {U V : X.AffineEtale} (r : U ⟶ V) (z : (adamsForms p N f j).obj (op V)) :
    (omegaHat (adamsOver p N f) j).obj.map ((adamsCharts p N f).map r).op
        (adamsSections p N f j V z) =
      adamsSections p N f j U ((adamsForms p N f j).map r.op z) :=
  letI := adamsAlgebra p N
  have := chartHom_etale U
  have := chartHom_etale V
  have := chartPoint_isIso f U
  have := chartPoint_isIso f V
  omegaHatInduced_map (completedBP p N) j f (chartHom V) (chartHom U) (chartSpec r)
    (chartSpec_hom r) (chartPoint f V) (chartPoint f U) (chartRingMap f r)
    (chartRingMap_spec f r) z

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The restriction of `Ω̂^j` to the charts induced
from `X` is the presheaf of completed base changes along `σ_p` of the relative `j`-forms of `X`. The
modules are raised to the universe of the sheaf; the ring is not changed. -/
def adamsFormsIso : adamsForms p N f j ⋙ ModuleCat.uliftFunctor.{u + 1} C ≅
    (adamsCharts p N f).op ⋙ (omegaHat (adamsOver p N f) j).obj :=
  NatIso.ofComponents
    (fun U => (ULift.moduleEquiv.trans (adamsSections p N f j U.unop)).toModuleIso)
    (fun {U V} r => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact (adamsSections_map p N f j r.unop z.down).symm)

theorem adamsFormsIso_app (U : X.AffineEtale) (z : (adamsForms p N f j).obj (op U)) :
    (adamsFormsIso p N f j).hom.app (op U) (ULift.up z) = adamsSections p N f j U z := by rfl

end Comparison

end Masullo.Foundations.PrismaticSite.ContinuousForms
