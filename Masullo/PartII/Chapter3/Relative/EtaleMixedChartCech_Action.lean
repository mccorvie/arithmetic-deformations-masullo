module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_LocalForms

/-!
# Relative forms over a varying affine test algebra

Use an explicit map from the test algebra to each affine intersection.
Restriction to the base recovers the original term of the complex and
the original maps, by checking the formula on products of differentials.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory KaehlerDifferential AlgebraicGeometry

universe u

variable (D : Type u) [CommRing D] {B A C T : Type u}
  [CommRing B] [CommRing A] [CommRing C] [CommRing T]
  [Algebra D A] [Algebra D C] [Algebra D T]

/-- A single degree with the action given by a specified ring map. -/
@[expose] def overTerm (r : B →+* A) (k : ℕ) : ModuleCat.{u} B :=
  letI := r.toAlgebra
  term D B A k

/-- Pullback over the test algebra. -/
@[expose] def overMap (r : B →+* A) (t : B →+* C) (f : A →+* C)
    (h : f.comp (algebraMap D A) = algebraMap D C) (e : f.comp r = t) (k : ℕ) :
    overTerm D r k ⟶ overTerm D t k :=
  letI := r.toAlgebra
  letI := t.toAlgebra
  termMap D B f h e k

/-- Identity law with the indicated coefficient action. -/
theorem overMap_id (r : B →+* A) (f : A →+* A)
    (h : f.comp (algebraMap D A) = algebraMap D A) (e : f.comp r = r)
    (hf : f = RingHom.id A) (k : ℕ) : overMap D r r f h e k = 𝟙 _ :=
  letI := r.toAlgebra
  termMap_id D B f h e hf k

/-- Composition law with the indicated coefficient actions. -/
theorem overMap_comp (r : B →+* A) (t : B →+* C) (u : B →+* T)
    (f : A →+* C) (g : C →+* T) (l : A →+* T)
    (h : f.comp (algebraMap D A) = algebraMap D C) (e : f.comp r = t)
    (h₁ : g.comp (algebraMap D C) = algebraMap D T) (e₁ : g.comp t = u)
    (h₂ : l.comp (algebraMap D A) = algebraMap D T) (e₂ : l.comp r = u)
    (hl : l = g.comp f) (k : ℕ) :
    overMap D r u l h₂ e₂ k = overMap D r t f h e k ≫ overMap D t u g h₁ e₁ k :=
  letI := r.toAlgebra
  letI := t.toAlgebra
  letI := u.toAlgebra
  termMap_comp D B f g l h e h₁ e₁ h₂ e₂ hl k

/-- The restriction between opens becomes invertible over any localization
of the test on which the two opens agree. -/
theorem overMap_open (r : B →+* A) (t : B →+* C) (f : A →+* C)
    (h : f.comp (algebraMap D A) = algebraMap D C) (e : f.comp r = t)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))] (S : Submonoid B)
    (hr : Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization (S.map r))))) ⊆
      Set.range (Spec.map (CommRingCat.ofHom f))) (k : ℕ) :
    IsIso ((ModuleCat.localizedModuleFunctor S).map (overMap D r t f h e k)) :=
  letI := r.toAlgebra
  letI := t.toAlgebra
  termMap_open D B f h e S hr k

variable [Algebra D B]

/-- Forgetting the additional action gives the original term. -/
@[expose] def overIso (r : B →+* A) (hr : r.comp (algebraMap D B) = algebraMap D A) (k : ℕ) :
    (ModuleCat.restrictScalars (algebraMap D B)).obj (overTerm D r k) ≅
      (deRhamComplex D A).X k := by
  letI := r.toAlgebra
  letI : IsScalarTower D B A := IsScalarTower.of_algebraMap_eq' hr.symm
  letI M := (ModuleCat.restrictScalars (algebraMap D B)).obj (overTerm D r k)
  letI N := (deRhamComplex D A).X k
  refine ⟨ModuleCat.ofHom (X := M) (Y := N)
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := ?_ },
    ModuleCat.ofHom (X := N) (Y := M)
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := ?_ }, rfl, rfl⟩
  · intro d x
    exact IsScalarTower.algebraMap_smul B d (show (⋀[A]^k (KaehlerDifferential D A)) from x)
  · intro d x
    exact (IsScalarTower.algebraMap_smul B d (show (⋀[A]^k (KaehlerDifferential D A)) from x)).symm

/-- A restriction with the prescribed formula on words is the same map
after forgetting the additional action. -/
theorem overIso_natural (r : B →+* A) (t : B →+* C) (f : A →+* C)
    (h : f.comp (algebraMap D A) = algebraMap D C) (e : f.comp r = t)
    (hr : r.comp (algebraMap D B) = algebraMap D A) (ht : t.comp (algebraMap D B) = algebraMap D C)
    (k : ℕ) (p : (deRhamComplex D A).X k ⟶ (deRhamComplex D C).X k)
    (hp : ∀ m : A, ∀ w : Fin k → A,
      p (m • exteriorPower.ιMulti A k (fun i ↦ KaehlerDifferential.D D A (w i))) =
        f m • exteriorPower.ιMulti C k (fun i ↦ KaehlerDifferential.D D C (f (w i)))) :
    (ModuleCat.restrictScalars (algebraMap D B)).map (overMap D r t f h e k) ≫
      (overIso D t ht k).hom = (overIso D r hr k).hom ≫ p := by
  let := r.toAlgebra
  let := t.toAlgebra
  rw [← cancel_epi (overIso D r hr k).inv, (overIso D r hr k).inv_hom_id_assoc]
  apply AmbientForms.deRham_ext
  intro m w
  exact (termMap_word D B f h e m w).trans (hp m w).symm

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
