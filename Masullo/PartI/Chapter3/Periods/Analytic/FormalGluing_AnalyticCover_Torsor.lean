module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCover_Space
public import TauCeti.RingTheory.Etale.Torsor.Basic
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.TensorProduct.Pi

/-!
# The group action and the self-intersection of the explicit pro-étale cover

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `K` be a tower of finite étale
domains over the ring of an affinoid with limit `U∞`, let `B` and `C` be finite étale algebras over
the level `Bₘ`, and write `V_B` for the explicit cover `coverObject K m B` of `U∞`.

* `coverProduct_isPullback`: `V_{B ⊗ C}` is the fibre product of `V_B` and `V_C` over `U∞`. The
  projections are given by the two inclusions into the tensor product.
* `coverAction`, `coverAut`: a commutative group which acts on `B` over `Bₘ` acts on `V_B` over
  `U∞`.
* `selfIntersection_isPullback`, `selfCopies`: if `B` is a finite étale torsor under a finite group
  `Γ`, the self-intersection of `V_B` over `U∞` is the explicit cover of the ring `Γ → B` of
  `Γ`-indexed copies of `B`. The first projection is given by the constant functions and the second
  by `b ↦ (g ↦ g • b)`.
* `copyInclusion_fst`, `copyInclusion_snd`: on the copy with index `g` the first projection is the
  identity and the second is the action of `g`.
* `copiesRing`: on every level the ring of the self-intersection is the product of `Γ`-indexed
  copies of the ring `B_{m+k} ⊗[Bₘ] B`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open KummerCircle
open scoped TensorProduct

section Algebra
variable (A B C : Type) [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]

/-- The tensor product of two étale algebras is étale. -/
theorem tensor_etale [Algebra.Etale A B] [Algebra.Etale A C] : Algebra.Etale A (B ⊗[A] C) :=
  .comp A B (B ⊗[A] C)

end Algebra

attribute [local instance] tensor_etale

/-- Two base changes along the same morphism `a : U ⟶ S`: the base change of a fibre product over
`S` is the fibre product of the base changes over `U`. -/
private theorem isPullback_product {A : Type*} [Category* A] {S U X Y Z E F P : A} {a : U ⟶ S}
    {x : X ⟶ S} {y : Y ⟶ S} {z₁ : Z ⟶ X} {z₂ : Z ⟶ Y} {e : E ⟶ U} {e' : E ⟶ X} {f : F ⟶ U}
    {f' : F ⟶ Y} {q : P ⟶ U} {q' : P ⟶ Z} {p₁ : P ⟶ E} {p₂ : P ⟶ F}
    (hE : IsPullback e e' a x) (hF : IsPullback f f' a y) (hZ : IsPullback z₁ z₂ x y)
    (hP : IsPullback q q' a (z₁ ≫ x)) (h₁ : p₁ ≫ e = q) (h₂ : p₂ ≫ f = q) (h₁' : p₁ ≫ e' = q' ≫ z₁)
    (h₂' : p₂ ≫ f' = q' ≫ z₂) : IsPullback p₁ p₂ e f := by
  subst h₁
  have h : IsPullback p₁ q' e' z₁ := .of_right hP h₁' hE
  have h' : IsPullback p₁ (q' ≫ z₂) (e' ≫ x) y := h.paste_vert hZ
  rw [← h₂', ← hE.w] at h'
  exact .of_bot h' h₂.symm hF

variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R] (K : RingTower D) (m : ℕ)
local notation "νD" => ν_X D.space (test_noetherian D)

section Product
variable (B C : Type) [CommRing B] [Algebra (K.level m) B] [Module.Finite (K.level m) B]
  [Algebra.Etale (K.level m) B] [CommRing C] [Algebra (K.level m) C]
  [Module.Finite (K.level m) C] [Algebra.Etale (K.level m) C]

/-- The étale space of `B ⊗[Bₘ] C` is the fibre product of the étale spaces of `B` and `C`. -/
theorem baseProduct_isPullback : IsPullback
    (baseChangeSpace K m (Algebra.TensorProduct.includeLeft : B →ₐ[K.level m] B ⊗[K.level m] C))
    (baseChangeSpace K m (Algebra.TensorProduct.includeRight : C →ₐ[K.level m] B ⊗[K.level m] C))
    (baseCover K m B) (baseCover K m C) :=
  arrow_isPullback (P := BaseRing K m (B ⊗[K.level m] C))
    (AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct (K.level m) (BaseRing K m B) (BaseRing K m C)))

theorem baseChangeSpace_cover {B C : Type} [CommRing B] [Algebra (K.level m) B]
    [Module.Finite (K.level m) B] [Algebra.Etale (K.level m) B] [CommRing C] [Algebra (K.level m) C]
    [Module.Finite (K.level m) C] [Algebra.Etale (K.level m) C] (φ : B →ₐ[K.level m] C) :
    baseChangeSpace K m φ ≫ baseCover K m B = baseCover K m C :=
  (algebraArrow_comp _ _).trans (congrArg (algebraArrow D) (baseChangeHom_map K m φ))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **Fibre products of explicit
covers.** The explicit cover given by `B ⊗[Bₘ] C` is the fibre product over `U∞` of the explicit
covers given by `B` and `C`, with the projections given by the two inclusions. -/
theorem coverProduct_isPullback : IsPullback
    (coverChange K m (Algebra.TensorProduct.includeLeft : B →ₐ[K.level m] B ⊗[K.level m] C))
    (coverChange K m (Algebra.TensorProduct.includeRight : C →ₐ[K.level m] B ⊗[K.level m] C))
    (coverMap K m B) (coverMap K m C) := by
  let := AnalyticEtale.finiteLimits (test_noetherian D)
  let i : B →ₐ[K.level m] B ⊗[K.level m] C := Algebra.TensorProduct.includeLeft
  let j : C →ₐ[K.level m] B ⊗[K.level m] C := Algebra.TensorProduct.includeRight
  have e : (νD).map (baseChangeSpace K m i) ≫ (νD).map (baseCover K m B) =
      (νD).map (baseCover K m (B ⊗[K.level m] C)) :=
    ((νD).map_comp _ _).symm.trans (congrArg (νD).map (baseChangeSpace_cover K m i))
  exact isPullback_product (cover_isPullback K m B) (cover_isPullback K m C)
    ((baseProduct_isPullback K m B C).map (νD)) (e ▸ cover_isPullback K m (B ⊗[K.level m] C))
    (coverChange_map K m i) (coverChange_map K m j) (coverChange_base K m i)
    (coverChange_base K m j)

end Product

section Action
variable (B : Type) [CommRing B] [Algebra (K.level m) B] [Module.Finite (K.level m) B]
  [Algebra.Etale (K.level m) B]

section General
variable {Γ : Type} [Group Γ] [MulSemiringAction Γ B] [SMulCommClass Γ (K.level m) B]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The automorphism of the explicit
cover given by an element of a group acting on `B`. -/
@[expose] def coverAction (g : Γ) : coverObject K m B ⟶ coverObject K m B :=
  coverChange K m (MulSemiringAction.toAlgHom (K.level m) B g)

/-- On the level `k` the action is `x ⊗ b ↦ x ⊗ g • b` on the ring `B_{m+k} ⊗[Bₘ] B`. -/
theorem coverAction_leg (g : Γ) (k : ℕ) :
    coverAction K m B g ≫ coverLeg K m B k = coverLeg K m B k ≫ (νD).map (algebraArrow D
      (coverHom K m (MulSemiringAction.toAlgHom (K.level m) B g) k)) :=
  coverChange_leg K m _ k

/-- The group acts by automorphisms over the limit `U∞`. -/
theorem coverAction_map (g : Γ) : coverAction K m B g ≫ coverMap K m B = coverMap K m B :=
  coverChange_map K m _

theorem coverAction_one : coverAction K m B (1 : Γ) = 𝟙 _ :=
  (congrArg (coverChange K m) (AlgHom.ext fun b ↦ one_smul Γ b)).trans (coverChange_id K m B)

theorem coverAction_comp (g h : Γ) :
    coverAction K m B g ≫ coverAction K m B h = coverAction K m B (g * h) :=
  (coverChange_comp K m _ _).trans (congrArg (coverChange K m)
    (AlgHom.ext fun b ↦ (mul_smul g h b).symm))

end General

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The action of a commutative group
on the explicit cover, by automorphisms over the limit `U∞`. -/
@[expose] def coverAut {Γ : Type} [CommGroup Γ] [MulSemiringAction Γ B]
    [SMulCommClass Γ (K.level m) B] : Γ →* Aut (Over.mk (coverMap K m B)) where
  toFun g := .of
    { hom := Over.homMk (coverAction K m B g) (coverAction_map K m B g)
      inv := Over.homMk (coverAction K m B g⁻¹) (coverAction_map K m B g⁻¹)
      hom_inv_id := Over.OverMorphism.ext ((coverAction_comp K m B g g⁻¹).trans
        ((congrArg (coverAction K m B) (mul_inv_cancel g)).trans (coverAction_one K m B)))
      inv_hom_id := Over.OverMorphism.ext ((coverAction_comp K m B g⁻¹ g).trans
        ((congrArg (coverAction K m B) (inv_mul_cancel g)).trans (coverAction_one K m B))) }
  map_one' := Aut.ext (Iso.ext (Over.OverMorphism.ext (coverAction_one K m B)))
  map_mul' g h := Aut.ext (Iso.ext (Over.OverMorphism.ext (((coverAction_comp K m B h g).trans
    (congrArg (coverAction K m B) (mul_comm h g))).symm)))

theorem coverAut_hom_left {Γ : Type} [CommGroup Γ] [MulSemiringAction Γ B]
    [SMulCommClass Γ (K.level m) B] (g : Γ) :
    (coverAut K m B g).asIso.hom.left = coverAction K m B g := rfl

end Action

section Intersection
variable (B : Type) [CommRing B] [Algebra (K.level m) B] [Module.Finite (K.level m) B]
  [Algebra.Etale (K.level m) B] (Γ : Type) [Group Γ] [Finite Γ] [MulSemiringAction Γ B]
  [SMulCommClass Γ (K.level m) B]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The self-intersection of the explicit cover: the
explicit object given by `B ⊗[Bₘ] B`. -/
@[expose] def selfIntersection : AnalyticProEtale D.space (test_noetherian D) :=
  coverObject K m (B ⊗[K.level m] B)

/-- The first projection of the self-intersection. -/
@[expose] def selfFst : selfIntersection K m B ⟶ coverObject K m B :=
  coverChange K m Algebra.TensorProduct.includeLeft

/-- The second projection of the self-intersection. -/
@[expose] def selfSnd : selfIntersection K m B ⟶ coverObject K m B :=
  coverChange K m Algebra.TensorProduct.includeRight

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The self-intersection is the fibre
product of the explicit cover with itself over the limit `U∞`. -/
theorem selfIntersection_isPullback :
    IsPullback (selfFst K m B) (selfSnd K m B) (coverMap K m B) (coverMap K m B) :=
  coverProduct_isPullback K m B B

/-- The explicit object given by the ring `Γ → B` of `Γ`-indexed copies of `B`. -/
@[expose] def copiesObject : AnalyticProEtale D.space (test_noetherian D) :=
  coverObject K m (Γ → B)

/-- The map of rings `b ↦ (g ↦ g • b)`. -/
@[expose] def orbitHom : B →ₐ[K.level m] (Γ → B) :=
  AlgHom.pi fun g ↦ MulSemiringAction.toAlgHom (K.level m) B g

/-- The map of rings which sends `b` to the constant function. -/
@[expose] def constantHom : B →ₐ[K.level m] (Γ → B) := AlgHom.pi fun _ ↦ AlgHom.id _ B

section Torsor
variable [h : Algebra.IsFiniteEtaleTorsor Γ (K.level m) B]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. For a finite étale torsor the ring `B ⊗[Bₘ] B` is the
ring of functions from the group to `B`. The map is `b ⊗ b' ↦ (g ↦ b (g • b'))`. -/
@[expose] def torsorEquiv : B ⊗[K.level m] B ≃ₐ[K.level m] (Γ → B) :=
  (AlgEquiv.ofBijective (MulSemiringAction.tensorToPi (K.level m) B Γ)
    h.bijective_tensorToPi).restrictScalars (K.level m)

theorem torsorEquiv_tmul (b b' : B) (g : Γ) : torsorEquiv K m B Γ (b ⊗ₜ b') g = b * g • b' :=
  MulSemiringAction.tensorToPi_tmul ..

theorem torsorEquiv_left : (torsorEquiv K m B Γ).toAlgHom.comp Algebra.TensorProduct.includeLeft =
    constantHom K m B Γ :=
  AlgHom.ext fun b ↦ funext fun g ↦ (torsorEquiv_tmul K m B Γ b 1 g).trans
    ((congrArg (b * ·) (smul_one g)).trans (mul_one b))

theorem torsorEquiv_right : (torsorEquiv K m B Γ).toAlgHom.comp
    Algebra.TensorProduct.includeRight = orbitHom K m B Γ :=
  AlgHom.ext fun b ↦ funext fun g ↦ (torsorEquiv_tmul K m B Γ 1 b g).trans (one_mul _)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The self-intersection of a
torsor.** If `B` is a finite étale torsor under `Γ`, the self-intersection of the explicit cover is
the explicit object of the `Γ`-indexed copies of `B`. -/
@[expose] def selfCopies : copiesObject K m B Γ ≅ selfIntersection K m B where
  hom := coverChange K m (torsorEquiv K m B Γ).toAlgHom
  inv := coverChange K m (torsorEquiv K m B Γ).symm.toAlgHom
  hom_inv_id := (coverChange_comp K m _ _).trans ((congrArg (coverChange K m)
    (AlgEquiv.comp_symm (torsorEquiv K m B Γ))).trans (coverChange_id K m _))
  inv_hom_id := (coverChange_comp K m _ _).trans ((congrArg (coverChange K m)
    (AlgEquiv.symm_comp (torsorEquiv K m B Γ))).trans (coverChange_id K m _))

/-- Under the identification with the copies, the first projection is given by the constant
functions. -/
theorem selfCopies_fst :
    (selfCopies K m B Γ).hom ≫ selfFst K m B = coverChange K m (constantHom K m B Γ) :=
  (coverChange_comp K m _ _).trans (congrArg (coverChange K m) (torsorEquiv_left K m B Γ))

/-- Under the identification with the copies, the second projection is given by the action. -/
theorem selfCopies_snd :
    (selfCopies K m B Γ).hom ≫ selfSnd K m B = coverChange K m (orbitHom K m B Γ) :=
  (coverChange_comp K m _ _).trans (congrArg (coverChange K m) (torsorEquiv_right K m B Γ))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The `Γ`-indexed copies of the explicit cover are the
fibre product of the cover with itself over `U∞`. -/
theorem copies_isPullback : IsPullback (coverChange K m (constantHom K m B Γ))
    (coverChange K m (orbitHom K m B Γ)) (coverMap K m B) (coverMap K m B) :=
  (selfIntersection_isPullback K m B).of_iso (selfCopies K m B Γ).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _)
    ((Category.comp_id _).trans ((Iso.eq_inv_comp _).mpr (selfCopies_fst K m B Γ)))
    ((Category.comp_id _).trans ((Iso.eq_inv_comp _).mpr (selfCopies_snd K m B Γ)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end Torsor

/-- The inclusion of the copy of the explicit cover with index `g`. -/
@[expose] def copyInclusion (g : Γ) : coverObject K m B ⟶ copiesObject K m B Γ :=
  coverChange K m (Pi.evalAlgHom (K.level m) (fun _ : Γ ↦ B) g)

/-- On the copy with index `g` the first projection is the identity. -/
theorem copyInclusion_fst (g : Γ) :
    copyInclusion K m B Γ g ≫ coverChange K m (constantHom K m B Γ) = 𝟙 _ :=
  (coverChange_comp K m _ _).trans (coverChange_id K m B)

/-- On the copy with index `g` the second projection is the action of `g`. -/
theorem copyInclusion_snd (g : Γ) :
    copyInclusion K m B Γ g ≫ coverChange K m (orbitHom K m B Γ) = coverAction K m B g :=
  coverChange_comp K m _ _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On every level the ring of the copies is the product
of copies of the ring `B_{m+k} ⊗[Bₘ] B`. -/
theorem copiesRing (k : ℕ) : Function.Bijective (fun (z : CoverRing K m (Γ → B) k) (g : Γ) ↦
    coverHom K m (Pi.evalAlgHom (K.level m) (fun _ : Γ ↦ B) g) k z) := by
  classical
  have := Fintype.ofFinite Γ
  have e : (fun (z : CoverRing K m (Γ → B) k) (g : Γ) ↦
      coverHom K m (Pi.evalAlgHom (K.level m) (fun _ : Γ ↦ B) g) k z) =
        Algebra.TensorProduct.piRight (K.level m) (K.level m) (StepRing K m k) (fun _ : Γ ↦ B) := by
    funext z g
    let φ : StepRing K m k ⊗[K.level m] (Γ → B) →ₐ[K.level m] StepRing K m k ⊗[K.level m] B :=
      Algebra.TensorProduct.map (AlgHom.id _ _) (Pi.evalAlgHom (K.level m) (fun _ : Γ ↦ B) g)
    let ψ : StepRing K m k ⊗[K.level m] (Γ → B) →ₐ[K.level m] StepRing K m k ⊗[K.level m] B :=
      (Pi.evalAlgHom (K.level m) (fun _ : Γ ↦ StepRing K m k ⊗[K.level m] B) g).comp
        (Algebra.TensorProduct.piRight (K.level m) (K.level m) (StepRing K m k)
          (fun _ : Γ ↦ B)).toAlgHom
    have h : φ = ψ := Algebra.TensorProduct.ext' fun _ _ ↦ rfl
    exact DFunLike.congr_fun h z
  rw [e]
  exact AlgEquiv.bijective _

end Intersection
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCover
