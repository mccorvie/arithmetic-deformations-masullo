module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientForms_Tower
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import StacksFrontier.RingTheory.DeRham.PolynomialHomotopy

/-!
# Change of ambient algebra and base

A commuting square induces the semilinear map on ordinary forms via the
Kähler map and its exterior powers. On the stabilized limit the resulting
map is characterized by substitution in the compatible families of words.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.AmbientForms

open CategoryTheory Limits Crystalline KaehlerDifferential

universe u

/-- Restrict coefficients degree by degree. -/
@[expose] def restrict {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S) :=
  (ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex (.up ℕ)

section Rings

variable {R S B C : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra S C] (σ : R →+* S) (f : B →+* C)

section

private def exteriorMap (hf : f.comp (algebraMap R B) = (algebraMap S C).comp σ) (k : ℕ) :
    (⋀[B]^k (KaehlerDifferential R B)) →ₛₗ[σ] (⋀[C]^k (KaehlerDifferential S C)) :=
  letI := σ.toAlgebra
  letI := f.toAlgebra
  letI := ((algebraMap S C).comp σ).toAlgebra
  letI : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq' hf.symm
  let l := exteriorPower.mapTower (S := C) k (KaehlerDifferential.map R S B C)
  { toFun := l
    map_add' := l.map_add
    map_smul' := fun r x ↦ by
      rw [← IsScalarTower.algebraMap_smul B r x, l.map_smul,
        ← IsScalarTower.algebraMap_smul C (σ r) (l x),
        ← IsScalarTower.algebraMap_smul C (algebraMap R B r) (l x)]
      exact congrArg (· • l x) (RingHom.congr_fun hf r) }

private theorem exteriorMap_word (hf : f.comp (algebraMap R B) = (algebraMap S C).comp σ)
    {k : ℕ} (m : B) (w : Fin k → B) :
    exteriorMap σ f hf k (m • exteriorPower.ιMulti B k (fun i ↦ D R B (w i))) =
      f m • exteriorPower.ιMulti C k (fun i ↦ D S C (f (w i))) := by
  let := σ.toAlgebra
  let := f.toAlgebra
  let := ((algebraMap S C).comp σ).toAlgebra
  have : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq' hf.symm
  change exteriorPower.mapTower (S := C) k (KaehlerDifferential.map R S B C)
    (m • exteriorPower.ιMulti B k (fun i ↦ D R B (w i))) = _
  rw [map_smul, exteriorPower.mapTower_ιMulti, ← IsScalarTower.algebraMap_smul C]
  simp only [KaehlerDifferential.map_D]
  rfl

end

/-- Extensionality on the ordinary affine de Rham terms over the base ring. -/
theorem deRham_ext {N : ModuleCat.{u} R} {k : ℕ}
    {p q : (deRhamComplex R B).X k ⟶ N}
    (h : ∀ m : B, ∀ w : Fin k → B,
      p (m • exteriorPower.ιMulti B k (fun i ↦ D R B (w i))) =
      q (m • exteriorPower.ιMulti B k (fun i ↦ D R B (w i)))) : p = q :=
  ModuleCat.hom_ext (LinearMap.ext_on
    (Crystalline.span_range_smul_ιMulti_eq_top (R := R) (D R B) (span_range_derivation R B) k)
    (by rintro _ ⟨b, rfl⟩; exact h (b 0) (fun i ↦ b i.succ)))

/-- Paper: Complete II.3.5.2.2, pp. 189–190. Relative de Rham pullback for a
commuting square, with scalars restricted along the bottom ring map. -/
def pull (hf : f.comp (algebraMap R B) = (algebraMap S C).comp σ) :
    deRhamComplex R B ⟶ (restrict σ).obj (deRhamComplex S C) where
  f k := ModuleCat.semilinearMapAddEquiv σ _ ((deRhamComplex S C).X k) (exteriorMap σ f hf k)
  comm' k j hkj := by
    change k + 1 = j at hkj
    subst j
    apply deRham_ext
    intro m w
    change (deRhamComplex S C).d k (k+1) (exteriorMap σ f hf k
      (m • exteriorPower.ιMulti B k (fun i ↦ D R B (w i)))) =
        exteriorMap σ f hf (k+1) ((deRhamComplex R B).d k (k+1)
          (m • exteriorPower.ιMulti B k (fun i ↦ D R B (w i))))
    rw [exteriorMap_word]
    have hd := deRhamComplex_d_smul_ιMulti_D (A := R) k (Fin.cons m w)
    have he := deRhamComplex_d_smul_ιMulti_D (A := S) k (f ∘ Fin.cons m w)
    simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ] at hd he
    rw [hd, he, ← one_smul B (exteriorPower.ιMulti B (k+1) _),
      exteriorMap_word, map_one, one_smul]

theorem pull_apply (hf : f.comp (algebraMap R B) = (algebraMap S C).comp σ)
    {k : ℕ} (m : B) (w : Fin k → B) :
    (pull σ f hf).f k (m • exteriorPower.ιMulti B k (fun i ↦ D R B (w i))) =
      f m • exteriorPower.ιMulti C k (fun i ↦ D S C (f (w i))) :=
  exteriorMap_word σ f hf m w

end Rings

section Limits

variable {A E : DividedPowerRing.{u}} {S : CrisBase A} {T : CrisBase E}
  [Algebra.FiniteType A S.R] [Algebra.FiniteType E T.R]
  {X : Cris S} {Y : Cris T} [Algebra.Smooth A X.B] [Algebra.Smooth E Y.B]
  {r t : ℕ}

/-- The compatible families of ambient words detect equality of linear maps. -/
theorem limitWord_ext (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) (hr : Slot.Bound X r)
    {k : ℕ} {N : ModuleCat.{u} A} {p q : (L (presentation X)).X k ⟶ N}
    (hpq : ∀ m (w : Fin k → X.B), p (limitWord X h m w) = q (limitWord X h m w)) :
    p = q := by
  let e := (HomologicalComplex.eval _ _ k).mapIso (comparison X h hr)
  apply (cancel_epi e.inv).mp
  apply deRham_ext
  intro m w
  let z := m • exteriorPower.ιMulti X.B k (fun i ↦ D A X.B (w i))
  change p ((comparison X h hr).inv.f k z) = q ((comparison X h hr).inv.f k z)
  rw [comparison_inv_apply, hpq]

/-- Paper: Complete II.3.5.2.2, pp. 189–190. Substitution on completed forms
for a square of ambient algebras. Its action on parameters characterizes it
even when the two stabilization bounds differ. -/
@[expose] def limitMap (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    (hr : Slot.Bound X r) (g : Y.B.ideal = E.ideal.map (algebraMap E Y.B))
    (ht : Slot.Bound Y t) (σ : A →+* E) (f : X.B →+* Y.B)
    (hf : f.comp (algebraMap A X.B) = (algebraMap E Y.B).comp σ) :
    L (presentation X) ⟶ (restrict σ).obj (L (presentation Y)) :=
  (comparison X h hr).hom ≫ pull σ f hf ≫ (restrict σ).map (comparison Y g ht).inv

theorem naturality (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    (hr : Slot.Bound X r) (g : Y.B.ideal = E.ideal.map (algebraMap E Y.B))
    (ht : Slot.Bound Y t) (σ : A →+* E) (f : X.B →+* Y.B)
    (hf : f.comp (algebraMap A X.B) = (algebraMap E Y.B).comp σ) :
    limitMap h hr g ht σ f hf ≫ (restrict σ).map (comparison Y g ht).hom =
      (comparison X h hr).hom ≫ pull σ f hf := by
  rw [limitMap, Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    (restrict σ).map_id, Category.comp_id]

theorem limitMap_apply (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    (hr : Slot.Bound X r) (g : Y.B.ideal = E.ideal.map (algebraMap E Y.B))
    (ht : Slot.Bound Y t) (σ : A →+* E) (f : X.B →+* Y.B)
    (hf : f.comp (algebraMap A X.B) = (algebraMap E Y.B).comp σ)
    {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    (limitMap h hr g ht σ f hf).f k (limitWord X h m w) =
      limitWord Y g (f m) (f ∘ w) := by
  change (comparison Y g ht).inv.f k
    ((pull σ f hf).f k ((comparison X h hr).hom.f k (limitWord X h m w))) = _
  rw [comparison_apply, pull_apply]
  exact comparison_inv_apply Y g ht _ (f ∘ w)

/-- In degree zero the induced map on the limits is the given ring map. -/
theorem limitMap_zero (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    (hr : Slot.Bound X r) (g : Y.B.ideal = E.ideal.map (algebraMap E Y.B))
    (ht : Slot.Bound Y t) (σ : A →+* E) (f : X.B →+* Y.B)
    (hf : f.comp (algebraMap A X.B) = (algebraMap E Y.B).comp σ)
    (z : (L (presentation X)).X 0) :
    (zero Y g ht).hom ((limitMap h hr g ht σ f hf).f 0 z) = f ((zero X h hr).hom z) := by
  let w : Fin 0 → X.B := Fin.elim0
  obtain ⟨m, rfl⟩ : ∃ m, limitWord X h m w = z :=
    ⟨(zero X h hr).hom z, (ConcreteCategory.bijective_of_isIso (zero X h hr).hom).1
      (zero_apply X h hr _ w)⟩
  rw [limitMap_apply, zero_apply, zero_apply]

/-- Substitutions compose on every completed form. We compare the underlying
values so that the equality is independent of how scalars are restricted. -/
theorem limitMap_comp {F : DividedPowerRing.{u}} {U : CrisBase F} [Algebra.FiniteType F U.R]
    {Z : Cris U} [Algebra.Smooth F Z.B] {v : ℕ}
    (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) (hr : Slot.Bound X r)
    (g : Y.B.ideal = E.ideal.map (algebraMap E Y.B)) (ht : Slot.Bound Y t)
    (l : Z.B.ideal = F.ideal.map (algebraMap F Z.B)) (hv : Slot.Bound Z v)
    (σ : A →+* E) (τ : E →+* F) (ρ : A →+* F)
    (f : X.B →+* Y.B) (p : Y.B →+* Z.B) (q : X.B →+* Z.B)
    (hf : f.comp (algebraMap A X.B) = (algebraMap E Y.B).comp σ)
    (hp : p.comp (algebraMap E Y.B) = (algebraMap F Z.B).comp τ)
    (hq : q.comp (algebraMap A X.B) = (algebraMap F Z.B).comp ρ)
    (hρ : τ.comp σ = ρ) (he : p.comp f = q) {k : ℕ} (x : (L (presentation X)).X k) :
    (limitMap g ht l hv τ p hp).f k ((limitMap h hr g ht σ f hf).f k x) =
      (limitMap h hr l hv ρ q hq).f k x := by
  let a := limitMap h hr g ht σ f hf
  let b := limitMap g ht l hv τ p hp
  let c := limitMap h hr l hv ρ q hq
  let i := ModuleCat.restrictScalarsComp'App σ τ ρ hρ.symm ((L (presentation Z)).X k)
  suffices a.f k ≫ (ModuleCat.restrictScalars σ).map (b.f k) = c.f k ≫ i.hom from
    ConcreteCategory.congr_hom this x
  apply limitWord_ext h hr
  intro m w
  change (limitMap g ht l hv τ p hp).f k
    ((limitMap h hr g ht σ f hf).f k (limitWord X h m w)) =
      (limitMap h hr l hv ρ q hq).f k (limitWord X h m w)
  rw [limitMap_apply, limitMap_apply, limitMap_apply]
  subst q
  rfl

end Limits

end Masullo.PartII.Chapter3.EtaleMixed.AmbientForms
