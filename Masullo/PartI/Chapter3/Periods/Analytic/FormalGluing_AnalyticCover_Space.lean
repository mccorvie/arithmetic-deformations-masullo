module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCover_Tower
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCover_Limits
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The explicit pro-étale cover given by a finite étale algebra over a level

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let `B₀ → B₁ → ⋯` be a tower of finite
étale domains over the ring of an affinoid, with limit `U∞` on the pro-étale site. Let `B` be a
finite étale algebra over a level `Bₘ`.

* `coverSpaces`, `coverObject`: the tower of the étale spaces of the rings `B_{m+k} ⊗[Bₘ] B`, and
  its limit on the pro-étale site.
* `cover_isPullback`: the limit is the fibre product of `U∞` and the étale space of `B` over the
  étale space of `Bₘ`, along the stage projection of `U∞`.
* `cover_mem`, `cover_family`: if `B` is faithfully flat over `Bₘ`, the projection to `U∞` is a
  covering in `ProEtale.analyticTopology`.
* `coverCoord`: the ring of functions on the level `k` is `B_{m+k} ⊗[Bₘ] B`, and the maps of the
  tower are the given maps of rings.
* `coverChange`: the construction is functorial in `B`.

No statement is made about the adic spectrum of a completion of the union of the rings.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity (affinoids)
open KummerCircle
open scoped TensorProduct

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R] (K : RingTower D) (m : ℕ)

/-- The morphisms of the tower of étale spaces are the morphisms given by the maps of rings. -/
theorem spaceMap_eq {k l : ℕ} (h : k ≤ l) :
    K.spaceMap h = algebraArrow D (K.levelHom h) :=
  eq_algebraArrow (K.levelHom h) (K.spaceMap_functions h)

variable (B : Type) [CommRing B] [Algebra (K.level m) B] [Module.Finite (K.level m) B]
  [Algebra.Etale (K.level m) B]

section Spaces

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The tower of the étale spaces of
the rings `B_{m+k} ⊗[Bₘ] B`. -/
@[expose] def coverSpaces : ℕᵒᵖ ⥤ AnalyticEtale D.space where
  obj k := algebraSpace D (CoverRing K m B k.unop)
  map f := algebraArrow D (coverStep K m B (leOfHom f.unop))
  map_id k := (congrArg (algebraArrow D) (coverStep_id K m B k.unop)).trans (algebraArrow_id D _)
  map_comp f g := (congrArg (algebraArrow D)
    (coverStep_comp K m B (leOfHom g.unop) (leOfHom f.unop)).symm).trans
    (algebraArrow_comp _ _).symm

theorem coverSpaces_affinoid (k : ℕ) : (coverSpaces K m B).obj (op k) ∈ affinoids D.space :=
  spaceModel_affinoid D (CoverRing K m B k)

/-- The étale space of `B`. -/
@[expose] def baseSpace : AnalyticEtale D.space := algebraSpace D (BaseRing K m B)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The finite étale map from the étale space of `B` to
the étale space of the level `m`. -/
@[expose] def baseCover : baseSpace K m B ⟶ (K.model m).etaleSpace := algebraArrow D (baseMap K m B)

/-- The projection from the étale space of `B_{m+k} ⊗[Bₘ] B` to that of `B_{m+k}`. -/
@[expose] def levelProjection (k : ℕ) :
    (coverSpaces K m B).obj (op k) ⟶ K.spaces.obj (op (m + k)) :=
  algebraArrow D (S := StepRing K m k) (coverLeft K m B k)

/-- The projection from the étale space of `B_{m+k} ⊗[Bₘ] B` to that of `B`. -/
@[expose] def levelToBase (k : ℕ) : (coverSpaces K m B).obj (op k) ⟶ baseSpace K m B :=
  algebraArrow D (coverRight K m B k)

theorem levelToBase_step {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (coverSpaces K m B).map f ≫ levelToBase K m B j.unop = levelToBase K m B i.unop :=
  (algebraArrow_comp _ _).trans (congrArg (algebraArrow D) (coverStep_right K m B (leOfHom f.unop)))

theorem levelProjection_step {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (coverSpaces K m B).map f ≫ levelProjection K m B j.unop =
      levelProjection K m B i.unop ≫ K.spaces.map ((shift m).map f) := by
  refine (algebraArrow_comp _ _).trans (Eq.trans ?_ (congrArg (levelProjection K m B i.unop ≫ ·)
    (spaceMap_eq K (Nat.add_le_add_left (leOfHom f.unop) m)).symm))
  exact (algebraArrow_comp (S := StepRing K m j.unop) (S' := StepRing K m i.unop)
    ((stepHom K m (leOfHom f.unop)).restrictScalars D.R) (coverLeft K m B i.unop)).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The étale space of `B_{m+k} ⊗[Bₘ] B` is the fibre
product of the étale spaces of `B_{m+k}` and `B` over the étale space of `Bₘ`. -/
theorem level_isPullback (k : ℕ) : IsPullback (levelProjection K m B k) (levelToBase K m B k)
    (K.spaceMap (Nat.le_add_right m k)) (baseCover K m B) := by
  rw [spaceMap_eq]
  exact arrow_isPullback (S := K.level m) (A := StepRing K m k) (φ := stepMap K m k)
    (ψ := baseMap K m B) (cover_spec_isPullback K m B k)

/-- The transition maps of the cover are base changes of those of the given tower. -/
theorem step_isPullback {i j : ℕᵒᵖ} (f : i ⟶ j) :
    IsPullback ((coverSpaces K m B).map f) (levelProjection K m B i.unop)
      (levelProjection K m B j.unop) (K.spaces.map ((shift m).map f)) := by
  have h := (level_isPullback K m B i.unop).flip
  have h' := (level_isPullback K m B j.unop).flip
  refine IsPullback.of_right (h₁₂ := levelToBase K m B j.unop)
    (h₂₂ := K.spaceMap (Nat.le_add_right m j.unop)) (v₁₃ := baseCover K m B) ?_
    (levelProjection_step K m B f) h'
  rw [levelToBase_step]
  have e : K.spaces.map ((shift m).map f) ≫ K.spaceMap (Nat.le_add_right m j.unop) =
      K.spaceMap (Nat.le_add_right m i.unop) :=
    (K.spaceMap_comp (Nat.le_add_right m j.unop)
      (Nat.add_le_add_left (leOfHom f.unop) m)).symm
  exact e ▸ h

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The transition maps of the cover are finite étale and
surjective. -/
theorem coverSpaces_transition {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (analyticData D.space (test_noetherian D)).transition ((coverSpaces K m B).map f) :=
  (analyticTransitionChange D.space (test_noetherian D)).of_isPullback
    (step_isPullback K m B f).flip (K.spaces_transition ((shift m).map f))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If `B` is not zero, the finite étale map from the
étale space of `B` to that of the level `m` is surjective. -/
theorem baseCover_transition [Nontrivial B] :
    (analyticData D.space (test_noetherian D)).transition (baseCover K m B) :=
  have : Nontrivial (BaseRing K m B) := inferInstanceAs (Nontrivial B)
  spaceMap_transition D (S := K.level m) (S' := BaseRing K m B) (test_noetherian D) _

end Spaces

/-- A faithfully flat algebra over a ring which is not zero is not zero. -/
theorem nontrivial_of_faithfullyFlat (R S : Type) [CommRing R] [Nontrivial R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] : Nontrivial S :=
  (FaithfulSMul.algebraMap_injective R S).nontrivial

section Object

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The explicit object of the
pro-étale site attached to `B`: the limit of the étale spaces of the rings `B_{m+k} ⊗[Bₘ] B`. -/
@[expose] def coverObject : AnalyticProEtale D.space (test_noetherian D) :=
  proTower (test_noetherian D) (coverSpaces K m B) (coverSpaces_transition K m B)

/-- The projection from the limit to the étale space of `B_{m+k} ⊗[Bₘ] B`. -/
@[expose] def coverLeg (k : ℕ) :
    coverObject K m B ⟶ (ν_X D.space (test_noetherian D)).obj ((coverSpaces K m B).obj (op k)) :=
  proLeg (test_noetherian D) (coverSpaces K m B) (coverSpaces_transition K m B) k

/-- The projections from the given limit to its levels. -/
@[expose] def stageLeg (n : ℕ) :
    K.limitSpace ⟶ (ν_X D.space (test_noetherian D)).obj (K.spaces.obj (op n)) :=
  proLeg (test_noetherian D) K.spaces K.spaces_transition n

local notation "νD" => ν_X D.space (test_noetherian D)

/-- The cone which defines the projection of the cover. -/
private def coverCone : Cone (shift m ⋙ K.spaces ⋙ νD) where
  pt := coverObject K m B
  π :=
    { app k := coverLeg K m B k.unop ≫ (νD).map (levelProjection K m B k.unop)
      naturality i j f := by
        have h : coverLeg K m B i.unop ≫ (νD).map ((coverSpaces K m B).map f) =
            coverLeg K m B j.unop := proLeg_step (test_noetherian D) (coverSpaces K m B)
              (coverSpaces_transition K m B) (leOfHom f.unop)
        have h' := ((νD).map_comp _ _).symm.trans
          ((congrArg (νD).map (levelProjection_step K m B f)).trans ((νD).map_comp _ _))
        refine (Category.id_comp _).trans ((congrArg (· ≫ _) h.symm).trans ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans
          (Category.assoc _ _ _).symm) }

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The projection from the explicit
cover to the limit of the given tower. -/
def coverMap : coverObject K m B ⟶ K.limitSpace :=
  (shiftLimit (test_noetherian D) K.spaces K.spaces_transition m).lift (coverCone K m B)

/-- On levels the projection of the cover is given by the inclusions of `B_{m+k}` in
`B_{m+k} ⊗[Bₘ] B`. -/
@[reassoc]
theorem coverMap_leg (k : ℕ) : coverMap K m B ≫ stageLeg K (m + k) =
    coverLeg K m B k ≫ (νD).map (levelProjection K m B k) :=
  (shiftLimit (test_noetherian D) K.spaces K.spaces_transition m).fac (coverCone K m B) (op k)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The projection from the explicit cover to the étale
space of `B`. -/
@[expose] def coverToBase : coverObject K m B ⟶ (νD).obj (baseSpace K m B) :=
  coverLeg K m B 0 ≫ (νD).map (levelToBase K m B 0)

theorem coverLeg_step {k l : ℕ} (h : k ≤ l) :
    coverLeg K m B l ≫ (νD).map ((coverSpaces K m B).map (homOfLE h).op) = coverLeg K m B k :=
  proLeg_step (test_noetherian D) (coverSpaces K m B) (coverSpaces_transition K m B) h

theorem coverLeg_base (k : ℕ) :
    coverLeg K m B k ≫ (νD).map (levelToBase K m B k) = coverToBase K m B := by
  have h := congrArg (νD).map (levelToBase_step K m B (homOfLE k.zero_le).op)
  rw [Functor.map_comp] at h
  refine (congrArg (coverLeg K m B k ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ _) (coverLeg_step K m B k.zero_le)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The explicit cover is the
pullback.** The limit of the étale spaces of the rings `B_{m+k} ⊗[Bₘ] B` is the fibre product of the
limit `U∞` of the tower and the étale space of `B` over the étale space of `Bₘ`. The map from `U∞`
is the projection to the stage `m`. -/
theorem cover_isPullback : IsPullback (coverMap K m B) (coverToBase K m B) (stageLeg K m)
    ((νD).map (baseCover K m B)) := by
  let := AnalyticEtale.finiteLimits (test_noetherian D)
  refine isPullback_of_levels
    (shiftLimit (test_noetherian D) K.spaces K.spaces_transition m)
    (proLimit (test_noetherian D) (coverSpaces K m B) (coverSpaces_transition K m B))
    (fun k ↦ (νD).map (levelProjection K m B k.unop))
    (fun k ↦ (νD).map (K.spaceMap (Nat.le_add_right m k.unop)))
    (fun k ↦ (νD).map (levelToBase K m B k.unop)) (fun f ↦ ?_) (fun f ↦ ?_)
    (fun k ↦ (level_isPullback K m B k.unop).map (νD)) (fun k ↦ coverMap_leg K m B k.unop)
    (fun k ↦ ?_) (fun k ↦ coverLeg_base K m B k.unop)
  · exact ((νD).map_comp _ _).symm.trans
      ((congrArg (νD).map (levelProjection_step K m B f)).trans ((νD).map_comp _ _))
  · exact ((νD).map_comp _ _).symm.trans (congrArg (νD).map (levelToBase_step K m B f))
  · exact proLeg_step (test_noetherian D) K.spaces K.spaces_transition (Nat.le_add_right m k.unop)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The explicit cover is a
covering** in the pro-étale topology, for a finite étale faithfully flat algebra `B` over the level
`m`. -/
theorem cover_mem [Module.FaithfullyFlat (K.level m) B] :
    Sieve.generate (Presieve.singleton (coverMap K m B)) ∈
      ProEtale.analyticTopology D.space (test_noetherian D) K.limitSpace :=
  have : Nontrivial B := nontrivial_of_faithfullyFlat (K.level m) B
  pullback_covers (test_noetherian D) (baseCover_transition K m B) (cover_isPullback K m B)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The projection of the explicit
cover is one of the maps which generate the pro-étale topology: it is pro-étale, and surjective on
points. -/
theorem cover_family [Module.FaithfullyFlat (K.level m) B] :
    arrows (analyticData D.space (test_noetherian D)) (coverMap K m B) ∧
      Function.Surjective
        ((proPoints (analyticData D.space (test_noetherian D))).map (coverMap K m B)) :=
  have : Nontrivial B := nontrivial_of_faithfullyFlat (K.level m) B
  pullback_family (test_noetherian D) (baseCover_transition K m B) (cover_isPullback K m B)

/-- Two morphisms to the explicit cover agree if they agree on all levels. -/
theorem cover_ext {U : AnalyticProEtale D.space (test_noetherian D)} {f g : U ⟶ coverObject K m B}
    (h : ∀ k, f ≫ coverLeg K m B k = g ≫ coverLeg K m B k) : f = g :=
  proTower_ext (test_noetherian D) (coverSpaces_transition K m B) h

end Object

section Functions

/-- The affinoid of the ring `B_{m+k} ⊗[Bₘ] B`. -/
@[expose] def coverTest (k : ℕ) : Test := algebraTest D (CoverRing K m B k)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The ring of functions on the level `k` of the
explicit cover is `B_{m+k} ⊗[Bₘ] B`. -/
@[expose] def coverCoord (k : ℕ) : CoverRing K m B k ≃+* (coverTest K m B k).R :=
  spaceCoord D (CoverRing K m B k)

/-- On functions the transition maps of the explicit cover are the maps `coverStep`. -/
theorem coverCoord_step {k l : ℕ} (h : k ≤ l) (x : CoverRing K m B k) :
    ρ(arrowTest (algebraArrow D (coverStep K m B h))) (coverCoord K m B k x) =
      coverCoord K m B l (coverStep K m B h x) := algebraArrow_coord _ x

/-- On functions the projection to the level `m + k` is the inclusion of `B_{m+k}`. -/
theorem coverCoord_left (k : ℕ) (x : StepRing K m k) :
    ρ(arrowTest (algebraArrow D (coverLeft K m B k))) (spaceCoord D (StepRing K m k) x) =
      coverCoord K m B k (coverLeft K m B k x) := algebraArrow_coord _ x

/-- On functions the projection to the étale space of `B` is the inclusion of `B`. -/
theorem coverCoord_right (k : ℕ) (b : BaseRing K m B) :
    ρ(arrowTest (algebraArrow D (coverRight K m B k))) (spaceCoord D (BaseRing K m B) b) =
      coverCoord K m B k (coverRight K m B k b) := algebraArrow_coord _ b

end Functions

section Change
variable {B} {C E : Type} [CommRing C] [Algebra (K.level m) C] [Module.Finite (K.level m) C]
  [Algebra.Etale (K.level m) C] [CommRing E] [Algebra (K.level m) E]
  [Module.Finite (K.level m) E] [Algebra.Etale (K.level m) E]

local notation "νD" => ν_X D.space (test_noetherian D)

private theorem paste {A : Type*} [Category* A] {x y y' z w : A} {f : x ⟶ y} {g : y ⟶ z}
    {f' : x ⟶ y'} {g' : y' ⟶ z} {l : z ⟶ w} (h : f ≫ g = f' ≫ g') :
    f ≫ g ≫ l = f' ≫ g' ≫ l := by
  rw [← Category.assoc, h, Category.assoc]

/-- The morphism of towers given by a map of algebras over the level `m`. -/
@[expose] def coverNat (φ : B →ₐ[K.level m] C) : coverSpaces K m C ⟶ coverSpaces K m B where
  app k := algebraArrow D (coverHom K m φ k.unop)
  naturality _ _ f := (algebraArrow_comp _ _).trans
    ((congrArg (algebraArrow D) (coverHom_step K m φ (leOfHom f.unop)).symm).trans
      (algebraArrow_comp _ _).symm)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The morphism of explicit covers given by a map of
algebras over the level `m`. -/
@[expose] def coverChange (φ : B →ₐ[K.level m] C) : coverObject K m C ⟶ coverObject K m B :=
  proMap (test_noetherian D) (coverSpaces_transition K m C) (coverSpaces_transition K m B)
    (coverNat K m φ)

@[reassoc]
theorem coverChange_leg (φ : B →ₐ[K.level m] C) (k : ℕ) :
    coverChange K m φ ≫ coverLeg K m B k =
      coverLeg K m C k ≫ (νD).map (algebraArrow D (coverHom K m φ k)) :=
  proMap_leg (test_noetherian D) _ _ (coverNat K m φ) k

variable (B) in
theorem coverChange_id : coverChange K m (AlgHom.id (K.level m) B) = 𝟙 (coverObject K m B) := by
  refine cover_ext K m B fun k ↦ (coverChange_leg K m _ k).trans ?_
  refine (congrArg (fun f ↦ coverLeg K m B k ≫ (νD).map f)
    ((congrArg (algebraArrow D) (coverHom_id K m k)).trans (algebraArrow_id D _))).trans ?_
  exact (congrArg (coverLeg K m B k ≫ ·) ((νD).map_id _)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem coverChange_comp (φ : B →ₐ[K.level m] C) (ψ : C →ₐ[K.level m] E) :
    coverChange K m ψ ≫ coverChange K m φ = coverChange K m (ψ.comp φ) := by
  refine cover_ext K m B fun k ↦ ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coverChange_leg K m φ k)).trans ?_)
  refine (paste (coverChange_leg K m ψ k)).trans (Eq.trans ?_ (coverChange_leg K m _ k).symm)
  refine congrArg (coverLeg K m E k ≫ ·) (((νD).map_comp _ _).symm.trans (congrArg (νD).map ?_))
  exact (algebraArrow_comp _ _).trans (congrArg (algebraArrow D) (coverHom_comp K m φ ψ k))

/-- The morphisms of explicit covers are morphisms over the limit of the given tower. -/
@[reassoc]
theorem coverChange_map (φ : B →ₐ[K.level m] C) :
    coverChange K m φ ≫ coverMap K m B = coverMap K m C := by
  refine (shiftLimit (test_noetherian D) K.spaces K.spaces_transition m).hom_ext fun k ↦ ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coverMap_leg K m B k.unop)).trans ?_)
  refine (paste (coverChange_leg K m φ k.unop)).trans (Eq.trans ?_ (coverMap_leg K m C k.unop).symm)
  refine congrArg (coverLeg K m C k.unop ≫ ·)
    (((νD).map_comp _ _).symm.trans (congrArg (νD).map ?_))
  exact (algebraArrow_comp _ _).trans (congrArg (algebraArrow D) (coverHom_left K m φ k.unop))

/-- The morphism of étale spaces given by a map of algebras over the level `m`. -/
@[expose] def baseChangeSpace (φ : B →ₐ[K.level m] C) : baseSpace K m C ⟶ baseSpace K m B :=
  algebraArrow D (baseChangeHom K m φ)

@[reassoc]
theorem coverChange_base (φ : B →ₐ[K.level m] C) :
    coverChange K m φ ≫ coverToBase K m B =
      coverToBase K m C ≫ (νD).map (baseChangeSpace K m φ) := by
  refine (paste (coverChange_leg K m φ 0)).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (coverLeg K m C 0 ≫ ·) (((νD).map_comp _ _).symm.trans
    ((congrArg (νD).map ?_).trans ((νD).map_comp _ _)))
  exact (algebraArrow_comp _ _).trans ((congrArg (algebraArrow D) (coverHom_right K m φ 0)).trans
    (algebraArrow_comp _ _).symm)

end Change
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
