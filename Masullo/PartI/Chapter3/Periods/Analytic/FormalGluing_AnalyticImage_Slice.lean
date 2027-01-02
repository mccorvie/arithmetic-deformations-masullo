module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticImage_Killing
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Slice
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Classes on a finite étale space killed by a finite étale algebra

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let `D` be a strongly noetherian
affinoid, `S` a finite étale algebra over its ring with étale space `V`, and `S'` a finite étale
algebra over `S` with étale space `V'`, such that `Spec S' → Spec S` is surjective. Let `x` be a
class of degree one with finite coefficients on the slice over `V` of the analytic étale site.

* `levelMap_one_of_killed`: if `x` is killed at `V' → V`, it is in the image of the comparison map
  `levelMap` of `V`.
* `levelMap_one_of_restrict`: the same if the restriction of `x` to the slice over `V'` vanishes.

The proof compares the double and triple fibre products of `Spec S'` over `Spec S` with their
étale spaces, on the slice over `Spec S` of the joined site.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticImage
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open Stacks.EtaleCohomology KummerCircle
open scoped TensorProduct
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Abstract
variable {C E : Type 1} [Category.{0} C] [Category.{0} E]

/-- Sections of a constant sheaf along a morphism may be compared after a functor of sites. -/
private theorem res_transfer (J : GrothendieckTopology C) (K : GrothendieckTopology E) (G : C ⥤ E)
    [G.IsContinuous J K] [G.IsCocontinuous J K] (A : Ab₁) {z w : C} (m : z ⟶ w)
    (h : Function.Bijective (res ((constantSheaf K Ab₁).obj A) (G.map m))) :
    Function.Bijective (res ((constantSheaf J Ab₁).obj A) m) := by
  let e := (constantRestrict J K G).hom.app A
  have he (c : C) : Function.Bijective (e.hom.app (op c)) := by
    have : IsIso ((sheafToPresheaf J Ab₁).map e) := inferInstance
    have : IsIso (e.hom.app (op c)) := inferInstanceAs
      (IsIso (((sheafToPresheaf J Ab₁).map e).app (op c)))
    exact ConcreteCategory.bijective_of_isIso (e.hom.app (op c))
  have hc : e.hom.app (op z) ∘ res ((constantSheaf J Ab₁).obj A) m =
      res ((constantSheaf K Ab₁).obj A) (G.map m) ∘ e.hom.app (op w) :=
    funext fun x ↦ (res_app e m x).symm
  exact (Function.Bijective.of_comp_iff' (he z) _).mp (hc ▸ h.comp (he w))

variable {J : GrothendieckTopology C} {i : C ⥤ E}

/-- A model over a model is a model on slices. -/
private def overModel {Z W : E} (M : Model i J Z) (M' : Model i J W) (w : W ⟶ Z)
    (r : M'.obj ⟶ M.obj) (hr : i.map r ≫ M.map = M'.map ≫ w) :
    Model (Over.post i ⋙ Over.map M.map) (J.over M.obj) (Over.mk w) where
  obj := Over.mk r
  map := Over.homMk M'.map hr.symm
  lift {z} f := by
    obtain ⟨T, hT, hl⟩ := M'.lift (z := z.left) f.left
    refine ⟨(Sieve.overEquiv z).symm T, (GrothendieckTopology.mem_over_iff _ _).mpr
      (((Sieve.overEquiv z).apply_symm_apply T).symm ▸ hT), fun u g hg ↦ ?_⟩
    obtain ⟨h, hh⟩ := hl g.left ((Sieve.overEquiv_symm_iff _ _).mp hg)
    have hf : f.left ≫ w = i.map z.hom ≫ M.map := Over.w f
    have e : h ≫ r = u.hom := by
      apply M.ext
      rw [i.map_comp, Category.assoc, hr, ← Category.assoc, hh, Category.assoc, hf,
        ← Category.assoc, ← i.map_comp, Over.w g]
    exact ⟨Over.homMk h e, Over.OverMorphism.ext hh⟩
  ext {z g g'} h := Over.OverMorphism.ext (M'.ext (congrArg (fun k ↦ k.left) h))

variable {L : GrothendieckTopology E} {A : Ab₁}

/-- An object over `Z` which receives a map from each member of a covering of `Z` covers the
terminal object of the slice. -/
private theorem slice_covers {Z W : E} (w : W ⟶ Z) {S : Sieve Z} (hS : S ∈ L Z)
    (h : ∀ ⦃y : E⦄ (f : y ⟶ Z), S f → ∃ k : y ⟶ W, k ≫ w = f) :
    CoversTerminal (L.over Z) (Over.mk (𝟙 Z)) (Over.mk w) := by
  refine ⟨(Sieve.overEquiv (Over.mk (𝟙 Z))).symm S, (GrothendieckTopology.mem_over_iff _ _).mpr
    (((Sieve.overEquiv (Over.mk (𝟙 Z))).apply_symm_apply S).symm ▸ hS), fun y f hf ↦ ?_⟩
  obtain ⟨k, hk⟩ := h f.left ((Sieve.overEquiv_symm_iff _ _).mp hf)
  exact ⟨Over.homMk k (hk.trans ((Category.comp_id _).symm.trans (Over.w f)))⟩

/-- Descent of a class of degree one on a slice, for a covering `W → Z` with double and triple fibre
products `W₂` and `W₃`, all of which have models. -/
private theorem slice_exists {Z W W₂ W₃ : E} {w : W ⟶ Z} {p₁ p₂ : W₂ ⟶ W} {a : W₃ ⟶ W}
    {b : W₃ ⟶ W₂} (h₂ : IsPullback p₁ p₂ w w) (h₃ : IsPullback a b w (p₁ ≫ w))
    (M : Model i J Z)
    (hc : (Over.post i ⋙ Over.map M.map).IsContinuous (J.over M.obj) (L.over Z))
    (hc' : (Over.post i ⋙ Over.map M.map).IsCocontinuous (J.over M.obj) (L.over Z))
    (hW : CoversTerminal (L.over Z) (Over.mk (𝟙 Z)) (Over.mk w))
    (N : Model i J W) (N₂ : Model i J W₂) (N₃ : Model i J W₃)
    (hN₂ : Function.Bijective (N₂.sections L A)) (hN₃ : Function.Bijective (N₃.sections L A))
    (r : N.obj ⟶ M.obj) (hr : i.map r ≫ M.map = N.map ≫ w)
    (u₁ u₂ : N₂.obj ⟶ N.obj) (hu₁ : i.map u₁ ≫ N.map = N₂.map ≫ p₁)
    (hu₂ : i.map u₂ ≫ N.map = N₂.map ≫ p₂)
    (v : N₃.obj ⟶ M.obj) (hv : i.map v ≫ M.map = N₃.map ≫ a ≫ w)
    (x : Sheaf.H.{2} ((constantSheaf (J.over M.obj) Ab₁).obj A) 1) (hx : KilledAt x (Over.mk r)) :
    ∃ y, restrictH.{2} (J.over M.obj) (L.over Z) (Over.post i ⋙ Over.map M.map) 1 A y = x := by
  have hr₂ : i.map (u₁ ≫ r) ≫ M.map = N₂.map ≫ p₁ ≫ w := by
    rw [i.map_comp, Category.assoc, hr, ← Category.assoc, hu₁, Category.assoc]
  have hu : u₂ ≫ r = u₁ ≫ r := M.ext (by
    rw [hr₂, i.map_comp, Category.assoc, hr, ← Category.assoc, hu₂, Category.assoc, h₂.w])
  let P := overModel M N w r hr
  let P₂ := overModel M N₂ (p₁ ≫ w) (u₁ ≫ r) hr₂
  let P₃ := overModel M N₃ (a ≫ w) v hv
  let q₁ : Over.mk (p₁ ≫ w) ⟶ Over.mk w := Over.homMk p₁
  let q₂ : Over.mk (p₁ ≫ w) ⟶ Over.mk w := Over.homMk p₂ h₂.w.symm
  have e₁₂ : a ≫ w = (b ≫ p₁) ≫ w := h₃.w.trans (Category.assoc _ _ _).symm
  have e₁₃ : a ≫ w = (b ≫ p₂) ≫ w := by rw [e₁₂, Category.assoc, Category.assoc, h₂.w]
  let t₁₂ := h₂.lift a (b ≫ p₁) e₁₂
  let t₁₃ := h₂.lift a (b ≫ p₂) e₁₃
  have c₁ : t₁₂ ≫ p₁ = a := h₂.lift_fst _ _ _
  have c₂ : t₁₂ ≫ p₂ = b ≫ p₁ := h₂.lift_snd _ _ _
  have d₁ : t₁₃ ≫ p₁ = a := h₂.lift_fst _ _ _
  have d₂ : t₁₃ ≫ p₂ = b ≫ p₂ := h₂.lift_snd _ _ _
  let s₁₂ : Over.mk (a ≫ w) ⟶ Over.mk (p₁ ≫ w) :=
    Over.homMk t₁₂ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w) c₁))
  let s₁₃ : Over.mk (a ≫ w) ⟶ Over.mk (p₁ ≫ w) :=
    Over.homMk t₁₃ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w) d₁))
  let s₂₃ : Over.mk (a ≫ w) ⟶ Over.mk (p₁ ≫ w) := Over.homMk b h₃.w.symm
  obtain ⟨y, -, hy⟩ := restrictH_one_exists Over.mkIdTerminal Over.mkIdTerminal hW q₁ q₂
    (fun z w₁ w₂ ↦ by
      have e : w₁.left ≫ w = w₂.left ≫ w := (Over.w w₁).trans (Over.w w₂).symm
      refine ⟨Over.homMk (h₂.lift w₁.left w₂.left e) ?_, Over.OverMorphism.ext (h₂.lift_fst _ _ _),
        Over.OverMorphism.ext (h₂.lift_snd _ _ _)⟩
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ w) (h₂.lift_fst _ _ _)).trans (Over.w w₁)))
    (fun _ h h' e e' ↦ Over.OverMorphism.ext (h₂.hom_ext (congrArg (fun k ↦ k.left) e)
      (congrArg (fun k ↦ k.left) e')))
    s₁₂ s₂₃ s₁₃ (Over.OverMorphism.ext (c₁.trans d₁.symm)) (Over.OverMorphism.ext c₂)
    (Over.OverMorphism.ext d₂.symm)
    (fun z w₁ w₂ w₃ ↦ by
      have e : w₂.left ≫ w = w₃.left ≫ w := (Over.w w₂).trans (Over.w w₃).symm
      let k := h₂.lift w₂.left w₃.left e
      have k₁ : k ≫ p₁ = w₂.left := h₂.lift_fst _ _ _
      have k₂ : k ≫ p₂ = w₃.left := h₂.lift_snd _ _ _
      have e' : w₁.left ≫ w = k ≫ p₁ ≫ w := by
        rw [← Category.assoc, k₁]
        exact (Over.w w₁).trans (Over.w w₂).symm
      let l := h₃.lift w₁.left k e'
      have l₁ : l ≫ a = w₁.left := h₃.lift_fst _ _ _
      have l₂ : l ≫ b = k := h₃.lift_snd _ _ _
      refine ⟨Over.homMk l ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) l₁).trans
        (Over.w w₁))), Over.OverMorphism.ext ?_, Over.OverMorphism.ext ?_, Over.OverMorphism.ext ?_⟩
      · exact (congrArg (l ≫ ·) c₁).trans l₁
      · exact (congrArg (l ≫ ·) c₂).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ p₁) l₂).trans k₁))
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p₂) l₂).trans k₂))
    P P₂ P₃ (Over.homMk u₁) (Over.homMk u₂ hu) (Over.OverMorphism.ext hu₁)
    (Over.OverMorphism.ext hu₂)
    (res_transfer (L.over Z) L (Over.forget Z) A P₂.map hN₂).2
    (res_transfer (L.over Z) L (Over.forget Z) A P₃.map hN₃).1 x hx
  exact ⟨y, hy⟩

end Abstract

section Joined
variable (D : Test) {S A B P : Type} [CommRing S] [Algebra D.R S] [Algebra.Etale D.R S]
  [CommRing A] [Algebra D.R A] [Algebra.Etale D.R A] [CommRing B] [Algebra D.R B]
  [Algebra.Etale D.R B] [CommRing P] [Algebra D.R P] [Algebra.Etale D.R P]
  {φ : S →ₐ[D.R] A} {ψ : S →ₐ[D.R] B} {j : A →ₐ[D.R] P} {k : B →ₐ[D.R] P}

local notation "In₂" => Bridge.inSecond (functionSpace D)
  (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))

/-- The morphism of the joined site given by a map of étale algebras. -/
private def joinedMap (φ : S →ₐ[D.R] A) : algebraObject D A ⟶ algebraObject D S :=
  (In₂).map (algebraEtaleMap D φ)

private theorem joinedMap_comp (φ : S →ₐ[D.R] A) (j : A →ₐ[D.R] P) :
    joinedMap D j ≫ joinedMap D φ = joinedMap D (j.comp φ) :=
  ((In₂).map_comp _ _).symm.trans (congrArg (In₂).map
    (MorphismProperty.Over.Hom.ext (sp_comp j.toRingHom φ.toRingHom).symm))

private theorem comp_eq (hP : IsPullback (sp j.toRingHom) (sp k.toRingHom) (sp φ.toRingHom)
    (sp ψ.toRingHom)) : j.comp φ = k.comp ψ :=
  AlgHom.ext fun x ↦ DFunLike.congr_fun
    (sp_inj ((sp_comp _ _).trans (hP.w.trans (sp_comp _ _).symm)) :
      j.toRingHom.comp φ.toRingHom = k.toRingHom.comp ψ.toRingHom) x

/-- A fibre product of spectra of étale algebras is a fibre product in the joined site. -/
private theorem joined_isPullback (hP : IsPullback (sp j.toRingHom) (sp k.toRingHom)
    (sp φ.toRingHom) (sp ψ.toRingHom)) :
    IsPullback (joinedMap D j) (joinedMap D k) (joinedMap D φ) (joinedMap D ψ) := by
  let Fo := Scheme.Etale.forget (Spec (CommRingCat.of D.R))
  have w : algebraEtaleMap D j ≫ algebraEtaleMap D φ =
      algebraEtaleMap D k ≫ algebraEtaleMap D ψ := MorphismProperty.Over.Hom.ext hP.w
  have w' : Fo.map (algebraEtaleMap D j) ≫ Fo.map (algebraEtaleMap D φ) =
      Fo.map (algebraEtaleMap D k) ≫ Fo.map (algebraEtaleMap D ψ) := Over.OverMorphism.ext hP.w
  have h₁ : IsPullback (Fo.map (algebraEtaleMap D j)) (Fo.map (algebraEtaleMap D k))
      (Fo.map (algebraEtaleMap D φ)) (Fo.map (algebraEtaleMap D ψ)) :=
    IsPullback.of_map (Over.forget _) w' hP
  exact (IsPullback.of_map Fo w h₁).map (In₂)

variable [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}

/-- A surjective map of spectra gives a covering of the terminal object of the slice. -/
private theorem joined_covers (hp : IsPseudoUniformizer (p : D.R)) (φ : S →ₐ[D.R] A)
    (h : Function.Surjective (sp φ.toRingHom)) :
    CoversTerminal ((affinoidSite D hp).over (algebraObject D S)) (Over.mk (𝟙 _))
      (Over.mk (joinedMap D φ)) := by
  let T : Sieve (algebraObject D S) :=
    { arrows := fun y f ↦ ∃ l : y ⟶ algebraObject D A, l ≫ joinedMap D φ = f
      downward_closed := by
        rintro _ _ _ ⟨l, rfl⟩ g
        exact ⟨g ≫ l, Category.assoc _ _ _⟩ }
  refine slice_covers (joinedMap D φ) (S := T) ?_ fun _ _ hf ↦ hf
  refine (Bridge.mem_second (functions_lift D hp) (y := algebraEtale D S) _).mpr
    ((etale_objectPoints (Spec (CommRingCat.of D.R)) (algebraEtale D S)).covering _ fun x ↦ ?_)
  obtain ⟨y, hy⟩ := h x
  exact ⟨algebraEtale D A, algebraEtaleMap D φ, ⟨𝟙 _, Category.id_comp _⟩, y, hy⟩

end Joined

section Tensor
variable (R S A B : Type) [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]
  [Algebra S A] [IsScalarTower R S A] [CommRing B] [Algebra R B] [Algebra S B]
  [IsScalarTower R S B]

private def firstPart : A →ₐ[R] A ⊗[S] B :=
  (Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] B).restrictScalars R

private def secondPart : B →ₐ[R] A ⊗[S] B :=
  (Algebra.TensorProduct.includeRight : B →ₐ[S] A ⊗[S] B).restrictScalars R

private theorem tensor_isPullback :
    IsPullback (sp (firstPart R S A B).toRingHom) (sp (secondPart R S A B).toRingHom)
      (sp (IsScalarTower.toAlgHom R S A).toRingHom) (sp (IsScalarTower.toAlgHom R S B).toRingHom) :=
  AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct S A B)

private theorem firstPart_comp : (firstPart R S A B).comp (IsScalarTower.toAlgHom R S A) =
    IsScalarTower.toAlgHom R S (A ⊗[S] B) := rfl

end Tensor

section Main
variable (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
  {S : Type} [CommRing S] [Algebra D.R S] [Algebra.Etale D.R S] (M : FiniteModel D S)
attribute [local instance] specSlice_continuous specSlice_cocontinuous adicSlice_continuous
  adicSlice_cocontinuous

local notation "An" => AnalyticEtale.topology D.space
local notation "Jt" => affinoidSite D

/-- A class on the étale space which extends to the slice of the joined site is in the image of the
comparison map. -/
private theorem levelMap_of_restrict (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf ((An).over M.etaleSpace) Ab₁).obj A) 1)
    (h : ∃ y, restrictH.{2} ((An).over M.etaleSpace) ((Jt hp).over (algebraObject D S))
      (adicSlice D M) 1 A y = x) : ∃ y, levelMap D M hp 1 A y = x := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨_, levelMap_restrict D M hp 1 A y⟩

variable {S' : Type} [CommRing S'] [Algebra D.R S'] [Module.Finite D.R S'] [Algebra.Etale D.R S']
  [Algebra S S'] [IsScalarTower D.R S S'] (M' : FiniteModel D S')

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **Classes killed by a finite étale
algebra are algebraic.** Let `S` be a finite étale algebra over the ring of `D` with étale space
`V`. Let `S'` be an `S`-algebra which is finite étale over the ring of `D`, with étale space `V'`,
and let `r : V' ⟶ V` be the morphism of étale spaces of `S → S'`. Suppose that `Spec S' → Spec S` is
surjective. A class of degree one with finite coefficients on the slice over `V` which is killed at
the object `r` of this slice is in the image of the comparison map of `V`. -/
theorem levelMap_one_of_killed (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A]
    (hS : Function.Surjective (sp (algebraMap S S'))) (r : M'.etaleSpace ⟶ M.etaleSpace)
    (hr : (functionSpace D).map r ≫ M.functions = M'.functions ≫
      (Scheme.Etale.forget _).map (algebraEtaleMap D (IsScalarTower.toAlgHom D.R S S')))
    (x : Sheaf.H.{2} ((constantSheaf ((An).over M.etaleSpace) Ab₁).obj A) 1)
    (hx : KilledAt x (Over.mk r)) : ∃ y, levelMap D M hp 1 A y = x := by
  have : Algebra.Etale S S' := .of_restrictScalars D.R S S'
  have : Module.Finite S S' := .of_restrictScalars_finite D.R S S'
  have : Module.Finite D.R (S' ⊗[S] S') := .trans S' _
  have : Algebra.Etale D.R (S' ⊗[S] S') := .comp D.R S' _
  have : Algebra.Etale S (S' ⊗[S] S') := .comp S S' _
  have : Module.Finite D.R (S' ⊗[S] (S' ⊗[S] S')) := .trans S' _
  have : Algebra.Etale D.R (S' ⊗[S] (S' ⊗[S] S')) := .comp D.R S' _
  let φ := IsScalarTower.toAlgHom D.R S S'
  let j₁ := firstPart D.R S S' S'
  let j₂ := secondPart D.R S S' S'
  let k₁ := firstPart D.R S S' (S' ⊗[S] S')
  let k₂ := secondPart D.R S S' (S' ⊗[S] S')
  obtain ⟨M₂⟩ := finiteModel_exists D (S' ⊗[S] S')
  obtain ⟨M₃⟩ := finiteModel_exists D (S' ⊗[S] (S' ⊗[S] S'))
  obtain ⟨u₁, hu₁⟩ := M'.map_exists M₂ j₁
  obtain ⟨u₂, hu₂⟩ := M'.map_exists M₂ j₂
  obtain ⟨v, hv⟩ := M.map_exists M₃ (k₁.comp φ)
  have h₂ : IsPullback (joinedMap D j₁) (joinedMap D j₂) (joinedMap D φ) (joinedMap D φ) :=
    joined_isPullback D (tensor_isPullback D.R S S' S')
  have h₃ : IsPullback (joinedMap D k₁) (joinedMap D k₂) (joinedMap D φ)
      (joinedMap D j₁ ≫ joinedMap D φ) := by
    rw [joinedMap_comp]
    exact joined_isPullback D (tensor_isPullback D.R S S' (S' ⊗[S] S'))
  refine levelMap_of_restrict D M hp A x ?_
  exact slice_exists h₂ h₃ M.model (adicSlice_continuous D M hp) (adicSlice_cocontinuous D M hp)
    (joined_covers D hp φ hS) M'.model M₂.model M₃.model
    (M₂.sections_bijective A hp) (M₃.sections_bijective A hp) r hr u₁ u₂ hu₁ hu₂ v
    (hv.trans (congrArg (M₃.model.map ≫ ·) (joinedMap_comp D φ k₁).symm)) x hx

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The same criterion in terms of
restriction: a class on the slice over `V` whose restriction along `r : V' ⟶ V` to the slice over
`V'` vanishes is in the image of the comparison map of `V`. -/
theorem levelMap_one_of_restrict (hp : IsPseudoUniformizer (p : D.R)) (A : Ab₁) [Finite A]
    (hS : Function.Surjective (sp (algebraMap S S'))) (r : M'.etaleSpace ⟶ M.etaleSpace)
    (hr : (functionSpace D).map r ≫ M.functions = M'.functions ≫
      (Scheme.Etale.forget _).map (algebraEtaleMap D (IsScalarTower.toAlgHom D.R S S')))
    (x : Sheaf.H.{2} ((constantSheaf ((An).over M.etaleSpace) Ab₁).obj A) 1)
    (hx : restrictOver.{2} An r 1 A x = 0) : ∃ y, levelMap D M hp 1 A y = x :=
  levelMap_one_of_killed D M M' hp A hS r hr x ((killedAt_iff_restrictOver An r x).mpr hx)

end Main
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticImage
