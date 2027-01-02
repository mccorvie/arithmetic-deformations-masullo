module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalForms
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Semilinear maps on affine crystalline forms

GB §3.1, p. 10. Pull the target PD derivation back along the ring map,
then descend the tensor map through the alternating relations. The word
formula controls the differential and all squares with fixed-base arrows.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.JointForms

open CategoryTheory Crystalline VerticalForms
open scoped TensorProduct

universe u
variable {A C : DividedPowerRing.{u}} {S : CrisBase A} {U : CrisBase C}
variable [Algebra.FiniteType A S.R] [Algebra.FiniteType C U.R]
variable {X Z : Cris S} {Y W : Cris U}

/-- View complexes over the target base as complexes over the source. -/
@[expose] def restrict (σ : A →+* C) :
    CochainComplex (ModuleCat.{u} C) ℕ ⥤ CochainComplex (ModuleCat.{u} A) ℕ :=
  (ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℕ)

section

private theorem differentials (σ : A →+* C) (f : X.B →+* Y.B)
    (hd : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers f)
    (hs : ∀ a, f (algebraMap A X.B a) = algebraMap C Y.B (σ a)) :
    ∃ τ : X.Omega →ₛₗ[f] Y.Omega, ∀ x, τ (X.d x) = Y.d (f x) := by
  let := f.toAlgebra
  let : Module X.B Y.Omega := Module.compHom _ f
  let : IsScalarTower X.B Y.B Y.Omega := IsScalarTower.of_compHom X.B Y.B Y.Omega
  let d : DividedPowerDerivation A X.B (algebraMap A X.B) Y.Omega :=
    { toDerivation := Y.d.toDerivation.compAlgebraMap X.B
      map_ringHom' := fun a ↦ (congrArg Y.d (hs a)).trans (Y.d.map_ringHom _)
      map_dpow' := fun n hn x hx ↦
        (congrArg Y.d (hd.map_dpow hx)).trans
          ((Y.d.map_dpow n hn (f x) (hd.ideal_comp (Ideal.mem_map_of_mem f hx))).trans
            (congrArg (· • Y.d (f x)) (hd.map_dpow hx).symm)) }
  obtain ⟨g, hg, _⟩ := X.d_universal d
  exact ⟨{ toFun := g, map_add' := g.map_add, map_smul' := g.map_smul }, hg⟩

private theorem alternating {f : X.B →+* Y.B} (τ : X.Omega →ₛₗ[f] Y.Omega) (k : ℕ) :
    ∃ g : X.forms k →ₛₗ[f] Y.forms k,
      ∀ ω, g (X.wedge ω) = Y.wedge (fun i ↦ τ (ω i)) := by
  let g := (Y.alternatingRelations k).mkQ.comp (PiTensorProduct.map (fun _ : Fin k ↦ τ))
  have h : X.alternatingRelations k ≤ LinearMap.ker g := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ω, ⟨i, j, hij, he⟩, rfl⟩
    refine LinearMap.mem_ker.mpr ((congrArg (Y.alternatingRelations k).mkQ
      (PiTensorProduct.map_tprod (fun _ : Fin k ↦ τ) ω)).trans ?_)
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span ⟨_, ⟨i, j, hij, congrArg τ he⟩, rfl⟩)
  exact ⟨(X.alternatingRelations k).liftQ g h, fun ω ↦
    ((X.alternatingRelations k).liftQ_apply g _).trans
      (congrArg (Y.alternatingRelations k).mkQ (PiTensorProduct.map_tprod (fun _ : Fin k ↦ τ) ω))⟩

private theorem existsForms (σ : A →+* C) (f : X.B →+* Y.B)
    (hd : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers f)
    (hs : ∀ a, f (algebraMap A X.B a) = algebraMap C Y.B (σ a)) :
    ∃ g : (D S).obj X ⟶ (restrict σ).obj ((D U).obj Y),
      ∀ k m (w : Fin k → X.B), g.f k (word X m w) = word Y (f m) (f ∘ w) := by
  obtain ⟨τ, hτ⟩ := differentials (X := X) (Y := Y) σ f hd hs
  choose v hv using alternating (X := X) (Y := Y) τ
  let r : X.B →ₛₗ[f] Y.B := { toFun := f, map_add' := map_add f, map_smul' := map_mul f }
  let t k := TensorProduct.map r (v k)
  let q (k : ℕ) : ((D S).obj X).X k ⟶ ((restrict σ).obj ((D U).obj Y)).X k :=
    ModuleCat.ofHom (X := ((D S).obj X).X k) (Y := ((restrict σ).obj ((D U).obj Y)).X k)
      { toFun := t k
        map_add' := (t k).map_add
        map_smul' := fun a x ↦ ((t k).map_smulₛₗ (algebraMap A X.B a) x).trans
          (congrArg (· • t k x) (hs a)) }
  have hq (k : ℕ) (m : X.B) (w : Fin k → X.B) :
      q k (word X m w) = word Y (f m) (f ∘ w) := by
    refine (TensorProduct.map_tmul r (v k) m (X.wedge (fun i ↦ X.d (w i)))).trans ?_
    rw [hv]
    exact congrArg (fun z ↦ f m ⊗ₜ[Y.B] Y.wedge z) (funext fun i ↦ hτ (w i))
  refine ⟨CochainComplex.ofHom q ?_, hq⟩
  intro k
  apply word_ext X k
  intro m w
  change q (k+1) (((D S).obj X).d k (k+1) (word X m w)) =
    ((D U).obj Y).d k (k+1) (q k (word X m w))
  rw [d_word, hq, hq, d_word, map_one, Fin.comp_cons]

end

/-- Paper: GB §3.1, p. 10. Semilinear substitution on the de Rham complex
of any two thickenings over the specified base rings. -/
def forms (σ : A →+* C) (f : X.B →+* Y.B)
    (hd : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers f)
    (hs : ∀ a, f (algebraMap A X.B a) = algebraMap C Y.B (σ a)) :
    (D S).obj X ⟶ (restrict σ).obj ((D U).obj Y) :=
  (existsForms (X := X) (Y := Y) σ f hd hs).choose

/-- On a PD word apply the ring map to the coefficient and all exact factors. -/
theorem forms_apply (σ : A →+* C) (f : X.B →+* Y.B)
    (hd : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers f)
    (hs : ∀ a, f (algebraMap A X.B a) = algebraMap C Y.B (σ a))
    {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    (forms (X := X) (Y := Y) σ f hd hs).f k (word X m w) = word Y (f m) (f ∘ w) :=
  (existsForms (X := X) (Y := Y) σ f hd hs).choose_spec k m w

/-- Commutative squares on rings with horizontal crystalline arrows
give commutative squares on the semilinear de Rham maps. -/
theorem forms_square (σ : A →+* C) (i : X ⟶ Z) (j : Y ⟶ W)
    {f : X.B →+* Y.B} {g : Z.B →+* W.B}
    (hf : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers f)
    (sf : ∀ a, f (algebraMap A X.B a) = algebraMap C Y.B (σ a))
    (hg : Z.B.dividedPowers.IsDPMorphism W.B.dividedPowers g)
    (sg : ∀ a, g (algebraMap A Z.B a) = algebraMap C W.B (σ a))
    (h : g.comp i.hom.toRingHom = j.hom.toRingHom.comp f) :
    (D S).map i ≫ forms σ g hg sg =
      forms σ f hf sf ≫ (restrict σ).map ((D U).map j) := by
  apply HomologicalComplex.Hom.ext
  funext k
  apply word_ext X k
  intro m w
  change (forms (X := Z) (Y := W) σ g hg sg).f k (((D S).map i).f k (word X m w)) =
    ((D U).map j).f k ((forms (X := X) (Y := Y) σ f hf sf).f k (word X m w))
  rw [map_word, forms_apply, forms_apply, map_word]
  exact congrArg₂ (word W) (RingHom.congr_fun h m) (funext fun l ↦ RingHom.congr_fun h (w l))

end Masullo.PartII.Chapter3.EtaleMixed.JointForms
