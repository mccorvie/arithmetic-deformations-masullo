module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCover_Models

/-!
# The rings `B_{m+k} ⊗[Bₘ] B`

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let `B₀ → B₁ → ⋯` be a tower of finite
étale domains over the ring of an affinoid, and let `B` be a finite étale algebra over a level `Bₘ`.
This file defines `StepRing K m k`, the ring `B_{m+k}` as an algebra over `Bₘ`, `BaseRing K m B`,
the ring `B` as an algebra over the ring of the affinoid, and `CoverRing K m B k`, the ring
`B_{m+k} ⊗[Bₘ] B`. The last two are finite étale over the ring of the affinoid.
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
variable {D : Test} (K : RingTower D) (m : ℕ)

/-- The ring of the level `m + k`, as an algebra over the level `m`. -/
@[expose] def StepRing (k : ℕ) : Type := K.level (m + k)

section Step
variable (k : ℕ)

instance stepCommRing : CommRing (StepRing K m k) := inferInstanceAs (CommRing (K.level (m + k)))

instance stepBaseAlgebra : Algebra D.R (StepRing K m k) :=
  inferInstanceAs (Algebra D.R (K.level (m + k)))

instance stepAlgebra : Algebra (K.level m) (StepRing K m k) :=
  (K.levelHom (Nat.le_add_right m k)).toRingHom.toAlgebra

theorem step_algebraMap : algebraMap (K.level m) (StepRing K m k) =
    (K.levelHom (Nat.le_add_right m k)).toRingHom := rfl

instance step_scalarTower : IsScalarTower D.R (K.level m) (StepRing K m k) :=
  .of_algebraMap_eq fun x ↦ ((K.levelHom (Nat.le_add_right m k)).commutes x).symm

instance step_finite : Module.Finite D.R (StepRing K m k) :=
  inferInstanceAs (Module.Finite D.R (K.level (m + k)))

instance step_etale : Algebra.Etale D.R (StepRing K m k) :=
  inferInstanceAs (Algebra.Etale D.R (K.level (m + k)))

end Step

/-- The transition maps of the levels, over the level `m`. -/
@[expose] def stepHom {k l : ℕ} (h : k ≤ l) : StepRing K m k →ₐ[K.level m] StepRing K m l where
  toRingHom := (K.levelHom (Nat.add_le_add_left h m)).toRingHom
  commutes' x := by
    have e : K.ring.map (homOfLE (Nat.le_add_right m k)) ≫
        K.ring.map (homOfLE (Nat.add_le_add_left h m)) =
          K.ring.map (homOfLE (Nat.le_add_right m l)) := (K.ring.map_comp _ _).symm
    exact ConcreteCategory.congr_hom e x

theorem stepHom_apply {k l : ℕ} (h : k ≤ l) (x : K.level (m + k)) :
    stepHom K m h x = K.levelHom (Nat.add_le_add_left h m) x := rfl

theorem stepHom_id (k : ℕ) : stepHom K m (le_refl k) = AlgHom.id _ _ :=
  AlgHom.ext fun x ↦ ConcreteCategory.congr_hom (K.ring.map_id (m + k)) x

theorem stepHom_comp {k l n : ℕ} (h : k ≤ l) (h' : l ≤ n) :
    (stepHom K m h').comp (stepHom K m h) = stepHom K m (h.trans h') :=
  AlgHom.ext fun x ↦ (ConcreteCategory.congr_hom (K.ring.map_comp
    (homOfLE (Nat.add_le_add_left h m)) (homOfLE (Nat.add_le_add_left h' m))) x).symm

variable (B : Type) [CommRing B] [Algebra (K.level m) B]

/-- An algebra over the level `m`, as an algebra over the ring of the affinoid. -/
@[expose] def BaseRing {D : Test} (_K : RingTower D) (_m : ℕ) (B : Type) : Type := B

instance baseCommRing : CommRing (BaseRing K m B) := inferInstanceAs (CommRing B)

instance baseLevelAlgebra : Algebra (K.level m) (BaseRing K m B) :=
  inferInstanceAs (Algebra (K.level m) B)

instance baseAlgebra : Algebra D.R (BaseRing K m B) :=
  ((algebraMap (K.level m) (BaseRing K m B)).comp (algebraMap D.R (K.level m))).toAlgebra

instance base_scalarTower : IsScalarTower D.R (K.level m) (BaseRing K m B) :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The ring `B_{m+k} ⊗[Bₘ] B`. -/
@[expose] def CoverRing (k : ℕ) : Type := StepRing K m k ⊗[K.level m] B

section Instances
variable (k : ℕ)

instance coverCommRing : CommRing (CoverRing K m B k) :=
  inferInstanceAs (CommRing (StepRing K m k ⊗[K.level m] B))

instance coverStepAlgebra : Algebra (StepRing K m k) (CoverRing K m B k) :=
  inferInstanceAs (Algebra (StepRing K m k) (StepRing K m k ⊗[K.level m] B))

instance coverLevelAlgebra : Algebra (K.level m) (CoverRing K m B k) :=
  inferInstanceAs (Algebra (K.level m) (StepRing K m k ⊗[K.level m] B))

instance coverBaseAlgebra : Algebra D.R (CoverRing K m B k) :=
  inferInstanceAs (Algebra D.R (StepRing K m k ⊗[K.level m] B))

instance cover_scalarTower : IsScalarTower D.R (K.level m) (CoverRing K m B k) :=
  inferInstanceAs (IsScalarTower D.R (K.level m) (StepRing K m k ⊗[K.level m] B))

instance cover_stepTower : IsScalarTower D.R (StepRing K m k) (CoverRing K m B k) :=
  inferInstanceAs (IsScalarTower D.R (StepRing K m k) (StepRing K m k ⊗[K.level m] B))

end Instances

section Finite
variable [Module.Finite (K.level m) B] [Algebra.Etale (K.level m) B]

instance base_finite : Module.Finite D.R (BaseRing K m B) :=
  have : Module.Finite (K.level m) (BaseRing K m B) :=
    inferInstanceAs (Module.Finite (K.level m) B)
  .trans (K.level m) _

instance base_etale : Algebra.Etale D.R (BaseRing K m B) :=
  have : Algebra.Etale (K.level m) (BaseRing K m B) :=
    inferInstanceAs (Algebra.Etale (K.level m) B)
  .comp D.R (K.level m) _

instance cover_finite (k : ℕ) : Module.Finite D.R (CoverRing K m B k) :=
  have : Module.Finite (StepRing K m k) (CoverRing K m B k) :=
    inferInstanceAs (Module.Finite (StepRing K m k) (StepRing K m k ⊗[K.level m] B))
  .trans (StepRing K m k) _

instance cover_etale (k : ℕ) : Algebra.Etale D.R (CoverRing K m B k) :=
  have : Algebra.Etale (StepRing K m k) (CoverRing K m B k) :=
    inferInstanceAs (Algebra.Etale (StepRing K m k) (StepRing K m k ⊗[K.level m] B))
  .comp D.R (StepRing K m k) _

end Finite

end Rings
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
