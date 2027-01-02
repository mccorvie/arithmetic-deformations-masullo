module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Affine
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Charts

/-!
# Continuous forms on completed base changes of affine schemes

Complete, Theorem II.3.8.3.1, pp. 211–212 (TeX 17346–17385).

Let `P` be a bounded prism with residue ring `C`, let `k → C` be a ring map and let `U = Spec R` be
an affine scheme over `k`. The reductions of the `p`-completion of `U ⊗_k C` are the spectra of
`C/p^(n+1) ⊗_k R`, and its continuous `j`-forms are the completed base change
`(C ⊗_k ⋀^j Ω_{R/k})^`. The identification is natural for all maps of affine schemes over `k`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open Masullo.Foundations.PrismaticSite.OpenDescent
open scoped TensorProduct

universe u

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p)

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "I" => Ideal.span {(p : C)}

variable {k : Type u} [CommRing k] [Algebra k (P.obj.carrier ⧸ P.obj.prism.ideal)]

local notation "σ" => Spec.map (CommRingCat.ofHom (algebraMap k C))

section Completion

variable (k) in
/-- The completion of the base change to `C`, as a functor on schemes over `k`. -/
@[expose] def completionFunctor : Over (Spec (CommRingCat.of k)) ⥤ PadicFormalTarget P :=
  Over.pullback σ ⋙ schemeCompletion P

variable {U V X : Scheme.{u}}

/-- The `p`-completion of the base change to `C` of a scheme over `k`. -/
@[expose] def completionOver (g : U ⟶ Spec (CommRingCat.of k)) : PadicFormalTarget P :=
  PadicFormalTarget.ofScheme P (pullback.snd g σ)

variable (g : U ⟶ Spec (CommRingCat.of k)) (q : V ⟶ Spec (CommRingCat.of k))

theorem completionFunctor_obj : (completionFunctor P k).obj (Over.mk g) = completionOver P g := by
  rfl

/-- The projection of a reduction to the original scheme. -/
@[expose] def completionProj (n : ℕ) : (completionOver P g).level n ⟶ U :=
  pullback.fst (pullback.snd g σ) (baseMap P n) ≫ pullback.fst g σ

theorem completionProj_step (n : ℕ) :
    (completionOver P g).step n ≫ completionProj P g (n + 1) = completionProj P g n :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst g σ) (pullback.lift_fst _ _ _))

/-- Each reduction is the base change of the original scheme. -/
theorem completionProj_cartesian (n : ℕ) :
    IsPullback (completionProj P g n) ((completionOver P g).proj n) g (baseMap P n ≫ σ) :=
  (IsPullback.of_hasPullback (pullback.snd g σ) (baseMap P n)).paste_horiz
    (IsPullback.of_hasPullback g σ)

variable {g q}

/-- The map of completions induced by a map of schemes over `k`. -/
@[expose] def completionHom (a : V ⟶ U) (w : a ≫ g = q) :
    completionOver P q ⟶ completionOver P g :=
  (completionFunctor P k).map (Over.homMk (U := Over.mk q) (V := Over.mk g) a w)

theorem completionHom_proj (a : V ⟶ U) (w : a ≫ g = q) (n : ℕ) :
    (completionHom P a w).app n ≫ completionProj P g n = completionProj P q n ≫ a := by
  have h₁ : (completionHom P a w).app n ≫ pullback.fst (pullback.snd g σ) (baseMap P n) =
      pullback.fst (pullback.snd q σ) (baseMap P n) ≫
        ((Over.pullback σ).map (Over.homMk (U := Over.mk q) (V := Over.mk g) a w)).left :=
    pullback.lift_fst _ _ _
  have h₂ : ((Over.pullback σ).map (Over.homMk (U := Over.mk q) (V := Over.mk g) a w)).left ≫
      pullback.fst g σ = pullback.fst q σ ≫ a := pullback.lift_fst _ _ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- Reductions of a map of completions are base changes of the original map. -/
theorem completionHom_cartesian (a : V ⟶ U) (w : a ≫ g = q) (n : ℕ) :
    IsPullback ((completionHom P a w).app n) (completionProj P q n) (completionProj P g n) a := by
  refine IsPullback.of_right ?_ (completionHom_proj P a w n) (completionProj_cartesian P g n).flip
  rw [(completionHom P a w).over, w]
  exact (completionProj_cartesian P q n).flip

theorem completionHom_etale (a : V ⟶ U) (w : a ≫ g = q) [Etale a] (n : ℕ) :
    Etale ((completionHom P a w).app n) :=
  MorphismProperty.of_isPullback (completionHom_cartesian P a w n).flip inferInstance

variable (f : X ⟶ Spec (CommRingCat.of k))

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The formal étale chart of the completion of
`X` induced by an étale chart of `X`. -/
@[expose] def inducedChart (a : U ⟶ X) [Etale a] : FormalEt (completionOver P f) where
  obj := completionOver P (a ≫ f)
  hom := completionHom P a rfl
  etale := completionHom_etale P a rfl

/-- Maps of étale charts of `X` induce maps of formal étale charts. -/
@[expose] def inducedChartMap (a : U ⟶ X) (b : V ⟶ X) [Etale a] [Etale b] (r : V ⟶ U)
    (w : r ≫ a = b) : inducedChart P f b ⟶ inducedChart P f a where
  left := completionHom P r (by rw [← Category.assoc, w])
  w := by
    refine ((completionFunctor P k).map_comp _ _).symm.trans
      (congrArg (completionFunctor P k).map ?_)
    exact Over.OverMorphism.ext w

end Completion

section Presentation

variable {U V X : Scheme.{u}} {g : U ⟶ Spec (CommRingCat.of k)} {q : V ⟶ Spec (CommRingCat.of k)}
  (x : AffinePoint g) (y : AffinePoint q)

/-- The spectrum of the base change of `R` to `C/p^(n+1)`, over the original scheme. -/
private def ringProj (n : ℕ) : Spec (CommRingCat.of (levelRing (k := k) (I ^ (n + 1)) x.ring)) ⟶ U :=
  Spec.map (CommRingCat.ofHom (levelInclusion (k := k) (I ^ (n + 1)) x.ring).toRingHom) ≫ x.map

private def ringBase (n : ℕ) :
    Spec (CommRingCat.of (levelRing (k := k) (I ^ (n + 1)) x.ring)) ⟶ baseLevel P n :=
  Spec.map (CommRingCat.ofHom (algebraMap (C ⧸ I ^ (n + 1)) ((C ⧸ I ^ (n + 1)) ⊗[k] x.ring)))

private theorem ring_cartesian [IsIso x.map] (n : ℕ) :
    IsPullback (ringProj P x n) (ringBase P x n) g (baseMap P n ≫ σ) := by
  have h₁ := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k (C ⧸ I ^ (n + 1)) x.ring)
  have h₂ : IsPullback x.map (specBase x.ring) g (𝟙 (Spec (CommRingCat.of k))) :=
    IsPullback.of_horiz_isIso ⟨by rw [x.w, Category.comp_id]⟩
  have h₃ := h₁.flip.paste_horiz h₂
  have e : Spec.map (CommRingCat.ofHom (algebraMap k (C ⧸ I ^ (n + 1)))) ≫
      𝟙 (Spec (CommRingCat.of k)) = baseMap P n ≫ σ :=
    (Category.comp_id _).trans (Spec.map_comp (CommRingCat.ofHom (algebraMap k C))
      (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1)))))
  rw [e] at h₃
  exact h₃

/-- The reduction of the completed base change of `Spec R` is `Spec (C/p^(n+1) ⊗ R)`. -/
def completionLevelIso [IsIso x.map] (n : ℕ) :
    Spec (CommRingCat.of (levelRing (k := k) (I ^ (n + 1)) x.ring)) ≅
    (completionOver P g).level n :=
  (ring_cartesian P x n).isoIsPullback _ _ (completionProj_cartesian P g n)

private theorem ringIso_proj [IsIso x.map] (n : ℕ) :
    (completionLevelIso P x n).hom ≫ completionProj P g n = ringProj P x n :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

private theorem ringIso_base [IsIso x.map] (n : ℕ) :
    (completionLevelIso P x n).hom ≫ (completionOver P g).proj n = ringBase P x n :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- The reduction of the completed base change of `Spec R` is the spectrum of `C/p^(n+1) ⊗ R`. -/
@[expose] def inducedPoint [IsIso x.map] (n : ℕ) : AffinePoint (levelBase (completionOver P g) n) where
  ring := levelRing (k := k) (I ^ (n + 1)) x.ring
  map := (completionLevelIso P x n).hom
  w := by
    rw [levelBase, ← Category.assoc, ringIso_base]
    exact (Spec.map_comp _ _).symm

/-- Over the original scheme the presentation is given by `r ↦ 1 ⊗ r`. -/
theorem inducedPoint_proj [IsIso x.map] (n : ℕ) : (inducedPoint P x n).map ≫ completionProj P g n =
    Spec.map (CommRingCat.ofHom (levelInclusion (k := k) (I ^ (n + 1)) x.ring).toRingHom) ≫ x.map :=
  ringIso_proj P x n

/-- Over the base the presentation is given by `c ↦ c ⊗ 1`. -/
theorem inducedPoint_base [IsIso x.map] (n : ℕ) : (inducedPoint P x n).map ≫ (completionOver P g).proj n =
    Spec.map (CommRingCat.ofHom
      (algebraMap (C ⧸ I ^ (n + 1)) ((C ⧸ I ^ (n + 1)) ⊗[k] x.ring))) :=
  ringIso_base P x n

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The presentation of the completed base change
of `Spec R` by the algebras `C/p^(n+1) ⊗ R` and their reduction maps. -/
@[expose] def inducedPresentation [IsIso x.map] : AffinePresentation (completionOver P g) where
  point := inducedPoint P x
  iso n := (completionLevelIso P x n).isIso_hom
  step n := levelReduce (k := k) x.ring (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
  step_w n := by
    apply (completionProj_cartesian P g (n + 1)).hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (inducedPoint_proj P x (n + 1))).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (completionProj_step P g n)).trans (inducedPoint_proj P x n))).symm
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.map) ?_)
      refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
      ext r
      exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (by rw [map_one]; rfl)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (inducedPoint_base P x (n + 1))).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((completionOver P g).cartesian n).w).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ baseStep P n) (inducedPoint_base P x n))))).symm
      refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _))
      ext c
      exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (by rw [map_one]; rfl)

/-- Maps of affine schemes over `k` are presented by base change of the algebra maps. -/
theorem inducedPresentation_map [IsIso x.map] [IsIso y.map] (a : V ⟶ U) (w : a ≫ g = q) (ρ : x.ring →ₐ[k] y.ring)
    (e : specMap ρ ≫ x.map = y.map ≫ a) (n : ℕ) :
    specMap (levelMap (I ^ (n + 1)) ρ) ≫ ((inducedPresentation P x).point n).map =
      ((inducedPresentation P y).point n).map ≫ (completionHom P a w).app n := by
  apply (completionProj_cartesian P g n).hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (inducedPoint_proj P x n)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (completionHom_proj P a w n)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ a) (inducedPoint_proj P y n))))).symm
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) e).trans (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ x.map) ?_)
      (Category.assoc _ _ _))
    refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _))
    ext r
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (inducedPoint_base P x n)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((completionHom P a w).over n)).trans (inducedPoint_base P y n))).symm
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    ext c
    exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (by rw [map_one]; rfl)

end Presentation

section Forms

variable {U V X : Scheme.{u}} {g : U ⟶ Spec (CommRingCat.of k)} {q : V ⟶ Spec (CommRingCat.of k)}
  (x : AffinePoint g) (y : AffinePoint q) (j : ℕ)

local notation "F" X:arg => ⋀[X]^j (KaehlerDifferential k X)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. Continuous relative `j`-forms on the completed
base change of `Spec R` along `k → C` are the completed base change `(C ⊗_k ⋀^j Ω_{R/k})^`. -/
def completedFormsSections [IsIso x.map] :
    AdicCompletion I (C ⊗[k] F x.ring) ≃ₗ[C] continuousForms (completionOver P g) j :=
  (completedFormsEquiv (k := k) I x.ring j).trans ((inducedPresentation P x).eval j).symm

theorem completedFormsSections_eval [IsIso x.map] (z : AdicCompletion I (C ⊗[k] F x.ring)) :
    (inducedPresentation P x).eval j (completedFormsSections P x j z) =
      completedFormsEquiv (k := k) I x.ring j z :=
  ((inducedPresentation P x).eval j).apply_symm_apply _

/-- At precision `p^(n+1)` the form of `c ⊗ ω` is `c` times the pullback of `ω`. -/
theorem completedFormsSections_of [IsIso x.map] (z : C ⊗[k] F x.ring) (n : ℕ) :
    ((inducedPresentation P x).eval j
      (completedFormsSections P x j (AdicCompletion.of I _ z))).val n =
        levelComparison (k := k) (I ^ (n + 1)) x.ring j z := by
  rw [completedFormsSections_eval]
  exact completedFormsEquiv_of I x.ring j z n

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The identification of continuous forms commutes
with restriction along every map of affine schemes over `k`. -/
theorem completedFormsSections_pull [IsIso x.map] [IsIso y.map] (a : V ⟶ U) (w : a ≫ g = q) (ρ : x.ring →ₐ[k] y.ring)
    (e : specMap ρ ≫ x.map = y.map ≫ a) (z : AdicCompletion I (C ⊗[k] F x.ring)) :
    continuousPull (completionHom P a w) j (completedFormsSections P x j z) =
      completedFormsSections P y j (restrict ρ j I z) := by
  apply ((inducedPresentation P y).eval j).injective
  refine Subtype.ext (funext fun n => ?_)
  refine ((inducedPresentation P y).eval_pull (inducedPresentation P x) j (completionHom P a w) n
    (levelMap (I ^ (n + 1)) ρ) (inducedPresentation_map P x y a w ρ e n) _).trans ?_
  rw [completedFormsSections_eval, completedFormsSections_eval]
  exact (completedFormsEquiv_restrict I j ρ ⟨{(p : C)}, by rw [Finset.coe_singleton]⟩ z n).symm

variable (f : X ⟶ Spec (CommRingCat.of k))

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The sections of `Ω̂^j` on the formal étale chart
induced by an affine étale chart `Spec R → X`. -/
def omegaHatInduced (a : U ⟶ X) [Etale a] (x : AffinePoint (a ≫ f)) [IsIso x.map] :
    AdicCompletion I (C ⊗[k] F x.ring) ≃ₗ[C]
      (omegaHat (completionOver P f) j).obj.obj (op (inducedChart P f a)) :=
  completedFormsSections P x j

/-- The section of `c ⊗ ω` on an induced chart, read at precision `p^(n+1)`. -/
theorem omegaHatInduced_of (a : U ⟶ X) [Etale a] (x : AffinePoint (a ≫ f)) [IsIso x.map]
    (z : C ⊗[k] F x.ring) (n : ℕ) :
    (omegaHatEval j (inducedChart P f a) (inducedPresentation P x)
      (omegaHatInduced P j f a x (AdicCompletion.of I _ z))).val n =
        levelComparison (k := k) (I ^ (n + 1)) x.ring j z :=
  (omegaHatEval_val j (inducedChart P f a) (inducedPresentation P x)
    (completedFormsSections P x j (AdicCompletion.of I _ z)) n).trans
      ((AffinePresentation.eval_val _ j _ n).symm.trans (completedFormsSections_of P x j z n))

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The restriction rule of `Ω̂^j` between induced
charts. -/
theorem omegaHatInduced_map (a : U ⟶ X) (b : V ⟶ X) [Etale a] [Etale b] (r : V ⟶ U)
    (w : r ≫ a = b) (x : AffinePoint (a ≫ f)) (y : AffinePoint (b ≫ f)) [IsIso x.map]
    [IsIso y.map] (ρ : x.ring →ₐ[k] y.ring) (e : specMap ρ ≫ x.map = y.map ≫ r)
    (z : AdicCompletion I (C ⊗[k] F x.ring)) :
    (omegaHat (completionOver P f) j).obj.map (inducedChartMap P f a b r w).op
        (omegaHatInduced P j f a x z) =
      omegaHatInduced P j f b y (restrict ρ j I z) :=
  completedFormsSections_pull P x y j r _ ρ e z

end Forms

end Masullo.Foundations.PrismaticSite.ContinuousForms
