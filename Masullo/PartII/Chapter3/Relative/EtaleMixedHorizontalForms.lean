module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalForms_Levels

/-! # Horizontal acyclicity by checking the maps on differential words

For Complete II.3.5.2.2, pp. 188–189, the level modules may be presented
using a different universal differential or live in a different universe.
It suffices to identify the terms and verify the substitution rule on
weighted differential words. The result concerns the ordinary precision
limit followed by the alternating coface complex.
-/

public section
noncomputable section

namespace Masullo.AffineCris.HorizontalForms

open CategoryTheory Crystalline Opposite

universe u v

local notation "Idx" => SimplexCategory × ℕᵒᵖ

attribute [local instance] ModuleCat.hasLimitsOfShape

variable {A : DividedPowerRing.{u}} {S : CrisBase A}

/-- The generator r times the wedge of the differentials of the entries of b. -/
@[expose] def word (X : Cris S) (μ : ℕ) (r : X.B) (b : Fin μ → X.B) :
    dividedPowerDifferentialForms (A := A) X.B.dividedPowers μ :=
  r • exteriorPower.ιMulti X.B μ
    (fun i ↦ dividedPowerDifferential (A := A) X.B.dividedPowers (b i))

/-- Pullback acts by substitution on the coefficient and in each slot. -/
theorem map_word {X Y : Cris S} (f : X ⟶ Y) (μ : ℕ) (r : X.B) (b : Fin μ → X.B) :
    (formsFunctor S μ).map f (word X μ r b) = word Y μ (f.hom r) (f.hom ∘ b) := by
  change mapDifferentialFormsOfDPMorphism X.B.ideal X.B.dividedPowers Y.B.dividedPowers
    f.hom f.pd μ (word X μ r b) = _
  rw [word, LinearMap.map_smulₛₗ, mapDifferentialFormsOfDPMorphism_ιMulti_d]
  rfl

/-- An arbitrary universal PD derivation gives the required termwise model.
For the conormal presentation one can take `X.d` and `X.d_universal`. -/
theorem word_model_of_universal (X : Cris S) (μ : ℕ) {M : Type u} [AddCommGroup M]
    [Module X.B M] (d : DividedPowerDerivation A X.B (algebraMap A X.B) M)
    (hd : ∀ {L : Type u} [AddCommGroup L] [Module X.B L]
      (D : DividedPowerDerivation A X.B (algebraMap A X.B) L),
      ∃! f : M →ₗ[X.B] L, ∀ b : X.B, f (d b) = D b)
    {W : Type v} [AddCommGroup W] [Module A W] [Module X.B W] [IsScalarTower A X.B W]
    (t : (⋀[X.B]^μ M) ≃ₗ[X.B] W) :
    ∃ e : (formsFunctor S μ).obj X ≃ₗ[A] W, ∀ (r : X.B) (b : Fin μ → X.B),
      e (word X μ r b) = t (r • exteriorPower.ιMulti X.B μ (fun i ↦ d (b i))) := by
  obtain ⟨a, ha⟩ := wedgeEquiv X μ d hd
  refine ⟨(a ≪≫ₗ t).restrictScalars A, fun r b ↦ ?_⟩
  change t (a (word X μ r b)) = _
  rw [word, map_smul, ha]

section

private theorem word_ext (X : Cris S) (μ : ℕ) {W : Type*} [AddCommGroup W] [Module A W]
    (f g : dividedPowerDifferentialForms (A := A) X.B.dividedPowers μ →ₗ[A] W)
    (h : ∀ r b, f (word X μ r b) = g (word X μ r b)) (x) : f x = g x := by
  suffices ∀ r : X.B, f (r • x) = g (r • x) by simpa only [one_smul] using this 1
  induction x using word_induction (A := A) X.B.dividedPowers μ with
  | word b => exact fun r ↦ h r b
  | zero => simp only [smul_zero, map_zero, implies_true]
  | add x y hx hy =>
    intro r
    rw [smul_add, map_add, map_add, hx, hy]
  | smul s x hx =>
    intro r
    rw [smul_smul, hx]

private theorem transfer {T : Idx ⥤ ModuleCat.{u} A} {D : Idx ⥤ ModuleCat.{v} A}
    (e : ∀ i, T.obj i ≃ₗ[A] D.obj i)
    (he : ∀ {i j} (f : i ⟶ j) x, D.map f (e i x) = e j (T.map f x))
    (h : ((cechAlexander _).obj T).Acyclic) : ((cechAlexander _).obj D).Acyclic := by
  let a : T ⋙ ModuleCat.uliftFunctor.{v} A ≅ D ⋙ ModuleCat.uliftFunctor.{u} A :=
    NatIso.ofComponents (fun i ↦ ((ULift.moduleEquiv : ULift.{v} (T.obj i) ≃ₗ[A] T.obj i)
      ≪≫ₗ e i ≪≫ₗ (ULift.moduleEquiv : ULift.{u} (D.obj i) ≃ₗ[A] D.obj i).symm).toModuleIso)
      (fun {i j} f ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact congrArg ULift.up (he f x.down).symm)
  apply (ulift_acyclic_iff.{v,u} _).mp
  intro i
  exact ((ulift_acyclic_iff.{u,v} _).mpr h i).of_iso ((cechAlexander _).mapIso a)

end

/-- Paper: Complete II.3.5.2.2, p. 189 and GB Corollary 5.2.2, p. 30.
An arbitrary level diagram computing the same modules is acyclic when
its arrows substitute in differential words. Both the chosen universal
derivation and the universe of the output modules may vary from the
canonical presentation. -/
theorem acyclic_of_words [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (μ : ℕ) (hμ : 0 < μ) (D : Idx ⥤ ModuleCat.{v} A)
    (w : ∀ i, ((levels π hπ).obj i).B → (Fin μ → ((levels π hπ).obj i).B) → D.obj i)
    (model : ∀ i, ∃ e : (formsFunctor S μ).obj ((levels π hπ).obj i) ≃ₗ[A] D.obj i,
      ∀ r b, e (word _ μ r b) = w i r b)
    (maps : ∀ {i j} (f : i ⟶ j) r b, D.map f (w i r b) =
      w j (((levels π hπ).map f).hom r) (((levels π hπ).map f).hom ∘ b)) :
    ((cechAlexander _).obj D).Acyclic := by
  choose e he using model
  refine transfer (T := levels π hπ ⋙ formsFunctor S μ) e ?_ (levels_acyclic π hπ μ hμ)
  intro i j f
  refine word_ext ((levels π hπ).obj i) μ ((D.map f).hom.comp (e i).toLinearMap)
    ((e j).toLinearMap.comp ((formsFunctor S μ).map ((levels π hπ).map f)).hom) ?_
  intro r b
  change D.map f (e i (word _ μ r b)) =
    e j ((formsFunctor S μ).map ((levels π hπ).map f) (word _ μ r b))
  rw [he, maps, map_word, he]

end Masullo.AffineCris.HorizontalForms
