module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCover_Rings

/-!
# The maps of the rings of the pro-étale cover given by a finite étale algebra

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let `B₀ → B₁ → ⋯` be a tower of finite
étale domains over the ring of an affinoid, and let `B` be a finite étale algebra over a level `Bₘ`.

* `CoverRing K m B k`: the ring `B_{m+k} ⊗[Bₘ] B`, with its maps `coverLeft` from `B_{m+k}`,
  `coverRight` from `B` and `coverStep` to the later levels.
* `cover_spec_isPullback`: its spectrum is the fibre product of the spectra of `B_{m+k}` and `B`.
* `coverHom`: the construction is functorial in `B`.

The étale spaces of these rings are in `FormalGluing_AnalyticCover_Space`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
open CategoryTheory TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open KummerCircle
open scoped TensorProduct

section Rings
variable {D : Test} (K : RingTower D) (m : ℕ) (B : Type) [CommRing B] [Algebra (K.level m) B]

/-- The structure map of `B`, over the ring of the affinoid. -/
@[expose] def baseMap : K.level m →ₐ[D.R] BaseRing K m B :=
  IsScalarTower.toAlgHom D.R (K.level m) (BaseRing K m B)

/-- The structure map of the level `m + k`, over the ring of the affinoid. -/
@[expose] def stepMap (k : ℕ) : K.level m →ₐ[D.R] StepRing K m k :=
  IsScalarTower.toAlgHom D.R (K.level m) (StepRing K m k)

/-- The map from `B_{m+k}` to `B_{m+k} ⊗[Bₘ] B`. -/
@[expose] def coverLeft (k : ℕ) : StepRing K m k →ₐ[D.R] CoverRing K m B k :=
  (Algebra.TensorProduct.includeLeft :
    StepRing K m k →ₐ[K.level m] StepRing K m k ⊗[K.level m] B).restrictScalars D.R

/-- The map from `B` to `B_{m+k} ⊗[Bₘ] B`. -/
@[expose] def coverRight (k : ℕ) : BaseRing K m B →ₐ[D.R] CoverRing K m B k :=
  (Algebra.TensorProduct.includeRight : BaseRing K m B →ₐ[K.level m]
    StepRing K m k ⊗[K.level m] BaseRing K m B).restrictScalars D.R

/-- The transition map from `B_{m+k} ⊗[Bₘ] B` to `B_{m+l} ⊗[Bₘ] B`. -/
@[expose] def coverStep {k l : ℕ} (h : k ≤ l) : CoverRing K m B k →ₐ[D.R] CoverRing K m B l :=
  (Algebra.TensorProduct.map (stepHom K m h) (AlgHom.id (K.level m) B)).restrictScalars D.R

theorem coverLeft_apply (k : ℕ) (x : StepRing K m k) :
    coverLeft K m B k x = (x ⊗ₜ[K.level m] (1 : B) : StepRing K m k ⊗[K.level m] B) := rfl

theorem coverRight_apply (k : ℕ) (b : B) :
    coverRight K m B k b = ((1 : StepRing K m k) ⊗ₜ[K.level m] b : StepRing K m k ⊗[K.level m] B) :=
  rfl

theorem coverStep_tmul {k l : ℕ} (h : k ≤ l) (x : StepRing K m k) (b : B) :
    coverStep K m B h (x ⊗ₜ[K.level m] b : StepRing K m k ⊗[K.level m] B) =
      (stepHom K m h x ⊗ₜ[K.level m] b : StepRing K m l ⊗[K.level m] B) := rfl

variable {K m B} in
/-- Maps out of `B_{m+k} ⊗[Bₘ] B` are determined by their values on pure tensors. -/
theorem cover_hom_ext {k : ℕ} {T : Type} [CommRing T] [Algebra D.R T]
    {f g : CoverRing K m B k →ₐ[D.R] T}
    (h : ∀ (x : StepRing K m k) (b : B), f (x ⊗ₜ[K.level m] b : StepRing K m k ⊗[K.level m] B) =
      g (x ⊗ₜ[K.level m] b : StepRing K m k ⊗[K.level m] B)) : f = g :=
  AlgHom.ext fun z ↦ DFunLike.congr_fun
    (Algebra.TensorProduct.ringHom_ext (f := f.toRingHom) (g := g.toRingHom)
      (RingHom.ext fun x ↦ h x 1) (RingHom.ext fun b ↦ h 1 b)) z

theorem coverStep_id (k : ℕ) : coverStep K m B (le_refl k) = AlgHom.id D.R _ :=
  cover_hom_ext fun x b ↦ congrArg (· ⊗ₜ[K.level m] b) (DFunLike.congr_fun (stepHom_id K m k) x)

theorem coverStep_comp {k l n : ℕ} (h : k ≤ l) (h' : l ≤ n) :
    (coverStep K m B h').comp (coverStep K m B h) = coverStep K m B (h.trans h') :=
  cover_hom_ext fun x b ↦
    congrArg (· ⊗ₜ[K.level m] b) (DFunLike.congr_fun (stepHom_comp K m h h') x)

theorem coverStep_left {k l : ℕ} (h : k ≤ l) :
    (coverStep K m B h).comp (coverLeft K m B k) =
      (coverLeft K m B l).comp ((stepHom K m h).restrictScalars D.R) := rfl

theorem coverStep_right {k l : ℕ} (h : k ≤ l) :
    (coverStep K m B h).comp (coverRight K m B k) = coverRight K m B l :=
  AlgHom.ext fun b ↦ congrArg (· ⊗ₜ[K.level m] (b : B)) (map_one (stepHom K m h))

/-- The spectrum of `B_{m+k} ⊗[Bₘ] B` is a fibre product. -/
theorem cover_spec_isPullback (k : ℕ) : IsPullback (sp (coverLeft K m B k).toRingHom)
    (sp (coverRight K m B k).toRingHom) (sp (stepMap K m k).toRingHom)
      (sp (baseMap K m B).toRingHom) :=
  AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct (K.level m) (StepRing K m k) (BaseRing K m B))

section Change
variable {B} {C E : Type} [CommRing C] [Algebra (K.level m) C] [CommRing E] [Algebra (K.level m) E]

/-- A map of algebras over the level `m`, over the ring of the affinoid. -/
@[expose] def baseChangeHom (φ : B →ₐ[K.level m] C) : BaseRing K m B →ₐ[D.R] BaseRing K m C :=
  (show BaseRing K m B →ₐ[K.level m] BaseRing K m C from φ).restrictScalars D.R

/-- The map from `B_{m+k} ⊗[Bₘ] B` to `B_{m+k} ⊗[Bₘ] C` given by a map from `B` to `C`. -/
@[expose] def coverHom (φ : B →ₐ[K.level m] C) (k : ℕ) :
    CoverRing K m B k →ₐ[D.R] CoverRing K m C k :=
  (Algebra.TensorProduct.map (AlgHom.id (K.level m) (StepRing K m k)) φ).restrictScalars D.R

theorem coverHom_tmul (φ : B →ₐ[K.level m] C) (k : ℕ) (x : StepRing K m k) (b : B) :
    coverHom K m φ k (x ⊗ₜ[K.level m] b : StepRing K m k ⊗[K.level m] B) =
      (x ⊗ₜ[K.level m] φ b : StepRing K m k ⊗[K.level m] C) := rfl

theorem coverHom_id (k : ℕ) : coverHom K m (AlgHom.id (K.level m) B) k = AlgHom.id D.R _ :=
  cover_hom_ext fun _ _ ↦ rfl

theorem coverHom_comp (φ : B →ₐ[K.level m] C) (ψ : C →ₐ[K.level m] E) (k : ℕ) :
    (coverHom K m ψ k).comp (coverHom K m φ k) = coverHom K m (ψ.comp φ) k :=
  cover_hom_ext fun _ _ ↦ rfl

theorem coverHom_step (φ : B →ₐ[K.level m] C) {k l : ℕ} (h : k ≤ l) :
    (coverHom K m φ l).comp (coverStep K m B h) = (coverStep K m C h).comp (coverHom K m φ k) :=
  cover_hom_ext fun _ _ ↦ rfl

theorem coverHom_left (φ : B →ₐ[K.level m] C) (k : ℕ) :
    (coverHom K m φ k).comp (coverLeft K m B k) = coverLeft K m C k :=
  AlgHom.ext fun x ↦ congrArg (fun c : C ↦ (x ⊗ₜ[K.level m] c : StepRing K m k ⊗[K.level m] C))
    (map_one φ)

theorem coverHom_right (φ : B →ₐ[K.level m] C) (k : ℕ) :
    (coverHom K m φ k).comp (coverRight K m B k) =
      (coverRight K m C k).comp (baseChangeHom K m φ) := rfl

theorem baseChangeHom_map (φ : B →ₐ[K.level m] C) :
    (baseChangeHom K m φ).comp (baseMap K m B) = baseMap K m C :=
  AlgHom.ext fun x ↦ φ.commutes x

end Change
end Rings
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
