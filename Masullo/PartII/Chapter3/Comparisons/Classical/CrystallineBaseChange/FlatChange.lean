module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.FlatCokernels
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Complete II.3.8.2.5, p. 208. Flatness of the terms and cokernels of the
closed fibre is preserved by étale base change and by change of prism, and it
can be tested on a Zariski cover of the residue algebra. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.FlatCokernels

open CategoryTheory TauCeti EtaleModel
open Masullo.ADIV.Interpolation.CrystallinePullback
open scoped Simplicial TensorProduct

universe u

open AlgebraicTopology

section Modules

variable {k R R' : Type u} [CommRing k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
    [Algebra R R'] [IsScalarTower k R R']

private theorem flat_baseChange {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M]
    [Module R M] [IsScalarTower k R M] [Module k N] [Module R N] [Module R' N]
    [IsScalarTower k R' N] [IsScalarTower R R' N] [IsScalarTower k R N]
    [Module.Flat R R'] [Module.Flat k M] (f : M →ₗ[R] N) (hf : IsBaseChange R' f) :
    Module.Flat k N := by
  have : Module.Flat k (R' ⊗[R] M) := by
    rw [Module.Flat.iff_lTensor_injective']
    intro I
    let i : M ⊗[k] I →ₗ[R] M ⊗[k] k := TensorProduct.AlgebraTensorModule.lTensor R M I.subtype
    have hi : Function.Injective i :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := M) I.subtype I.subtype_injective
    have hj := Module.Flat.lTensor_preserves_injective_linearMap (M := R') i hi
    let e (Q : Type u) [AddCommGroup Q] [Module k Q] :=
      TensorProduct.AlgebraTensorModule.assoc k R R' R' M Q
    have he (x) : e k (I.subtype.lTensor (R' ⊗[R] M) x) = i.lTensor R' (e I x) := by
      induction x with
      | tmul a b =>
        induction a with
        | tmul a c => rfl
        | add a c ha hc => simp only [TensorProduct.add_tmul, map_add, ha, hc]
      | add a b ha hb => simp only [map_add, ha, hb]
    intro x y h
    apply (e I).injective
    apply hj
    rw [← he, ← he, h]
  exact Module.Flat.of_linearEquiv (hf.equiv.restrictScalars k).symm

private theorem coker_baseChange {X₀ X₁ Y₀ Y₁ : Type u} [AddCommGroup X₀] [AddCommGroup X₁]
    [AddCommGroup Y₀] [AddCommGroup Y₁] [Module R X₀] [Module R X₁] [Module R Y₀] [Module R Y₁]
    [Module R' Y₀] [Module R' Y₁] [IsScalarTower R R' Y₀] [IsScalarTower R R' Y₁]
    (d : X₀ →ₗ[R] X₁) (d' : Y₀ →ₗ[R'] Y₁) (f₀ : X₀ →ₗ[R] Y₀) (f₁ : X₁ →ₗ[R] Y₁)
    (h₀ : IsBaseChange R' f₀) (h₁ : IsBaseChange R' f₁) (h : ∀ x, f₁ (d x) = d' (f₀ x)) :
    ∃ g : (X₁ ⧸ LinearMap.range d) →ₗ[R] (Y₁ ⧸ LinearMap.range d'), IsBaseChange R' g := by
  let q := (LinearMap.range d).mkQ
  let q' := (LinearMap.range d').mkQ
  let π := q.baseChange R'
  have hπ : Function.Surjective π := LinearMap.lTensor_surjective R' (Submodule.mkQ_surjective _)
  let m := q' ∘ₗ h₁.equiv.toLinearMap
  have hm : Function.Surjective m := (Submodule.mkQ_surjective _).comp h₁.equiv.surjective
  have he (x : R' ⊗[R] X₀) : h₁.equiv (d.baseChange R' x) = d' (h₀.equiv x) := by
    induction x with
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, h, map_smul]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hk : LinearMap.ker π = LinearMap.ker m := by
    ext x
    have h₂ := lTensor_exact R' (LinearMap.exact_map_mkQ_range d) (Submodule.mkQ_surjective _) x
    refine h₂.trans ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨h₀.equiv y, (he y).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨h₀.equiv.symm y, h₁.equiv.injective ?_⟩
      exact (he _).trans ((congrArg d' (h₀.equiv.apply_symm_apply y)).trans hy)
  let e := (π.quotKerEquivOfSurjective hπ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hk ≪≫ₗ
    m.quotKerEquivOfSurjective hm
  have hx (x : X₁) : e ((1 : R') ⊗ₜ[R] q x) = q' (f₁ x) := by
    have h₃ : (π.quotKerEquivOfSurjective hπ).symm ((1 : R') ⊗ₜ[R] q x) =
        Submodule.Quotient.mk ((1 : R') ⊗ₜ[R] x) := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    refine (congrArg (fun z => m.quotKerEquivOfSurjective hm (Submodule.quotEquivOfEq _ _ hk z)) h₃).trans ?_
    refine (congrArg q' (h₁.equiv_tmul 1 x)).trans ?_
    rw [one_smul]
  let g : (X₁ ⧸ LinearMap.range d) →ₗ[R] (Y₁ ⧸ LinearMap.range d') :=
    (LinearMap.range d).liftQ ((q'.restrictScalars R) ∘ₗ f₁) (by
      rintro _ ⟨x, rfl⟩
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      exact ⟨f₀ x, (h x).symm⟩)
  refine ⟨g, IsBaseChange.of_equiv e fun x => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  exact hx x

private theorem flat_range {X₀ X₁ : Type u} [AddCommGroup X₀] [AddCommGroup X₁] [Module k X₀]
    [Module k X₁] [Module R X₀] [Module R X₁] [IsScalarTower k R X₀] [IsScalarTower k R X₁]
    (d : X₀ →ₗ[k] X₁) (d' : X₀ →ₗ[R] X₁) (h : ∀ x, d' x = d x) :
    Module.Flat k (X₁ ⧸ LinearMap.range d) ↔ Module.Flat k (X₁ ⧸ LinearMap.range d') := by
  have hr : LinearMap.range d = (LinearMap.range d').restrictScalars k := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨y, (h y).trans hy⟩, fun ⟨y, hy⟩ => ⟨y, (h y).symm.trans hy⟩⟩
  let e := (Submodule.quotEquivOfEq _ _ hr) ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv k (LinearMap.range d')
  exact Module.Flat.equiv_iff e

end Modules

section Rings

/-- A differential on algebras over R, linear over the action through the
structure maps. -/
@[expose] def Semi {R A₀ A₁ : Type u} [CommRing R] [CommRing A₀] [CommRing A₁] (μ₀ : R →+* A₀)
    (μ₁ : R →+* A₁) (d : A₀ → A₁) : Prop := ∀ r x, d (μ₀ r * x) = μ₁ r * d x

variable {k R A₀ A₁ : Type u} [CommRing k] [CommRing R] [CommRing A₀] [CommRing A₁]
    [Algebra k R] [Algebra k A₀] [Algebra k A₁]

private theorem baseChange_of_pushout {R' B : Type u} [CommRing R'] [CommRing B]
    [Algebra R R'] (μ : R →+* A₀) (ν : R' →+* B) (θ : A₀ →+* B)
    (h : IsPushout (CommRingCat.ofHom (algebraMap R R')) (CommRingCat.ofHom μ) (CommRingCat.ofHom ν)
      (CommRingCat.ofHom θ)) :
    letI := μ.toAlgebra
    letI := ν.toAlgebra
    letI := (ν.comp (algebraMap R R')).toAlgebra
    haveI : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq' rfl
    ∃ f : A₀ →ₗ[R] B, (∀ x, f x = θ x) ∧ IsBaseChange R' f := by
  let := μ.toAlgebra
  let := ν.toAlgebra
  let := (ν.comp (algebraMap R R')).toAlgebra
  let := θ.toAlgebra
  have : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R A₀ B := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom h.w)
  have hp : Algebra.IsPushout R R' A₀ B := CommRingCat.isPushout_iff_isPushout.mp h
  exact ⟨_, fun _ => rfl, hp.out⟩

/-- Flatness of a cokernel passes to a flat base change of the residue algebra. -/
theorem coker_flat {R' B₀ B₁ : Type u} [CommRing R'] [CommRing B₀] [CommRing B₁]
    [Algebra k R'] [Algebra k B₀] [Algebra k B₁]
    (w : R →ₐ[k] R') (μ₀ : R →ₐ[k] A₀) (μ₁ : R →ₐ[k] A₁) (ν₀ : R' →ₐ[k] B₀) (ν₁ : R' →ₐ[k] B₁)
    (θ₀ : A₀ →+* B₀) (θ₁ : A₁ →+* B₁)
    (h₀ : IsPushout (CommRingCat.ofHom w.toRingHom) (CommRingCat.ofHom μ₀.toRingHom)
      (CommRingCat.ofHom ν₀.toRingHom) (CommRingCat.ofHom θ₀))
    (h₁ : IsPushout (CommRingCat.ofHom w.toRingHom) (CommRingCat.ofHom μ₁.toRingHom)
      (CommRingCat.ofHom ν₁.toRingHom) (CommRingCat.ofHom θ₁))
    (d : A₀ →ₗ[k] A₁) (d' : B₀ →ₗ[k] B₁) (hd : Semi μ₀.toRingHom μ₁.toRingHom d)
    (hd' : Semi ν₀.toRingHom ν₁.toRingHom d') (hθ : ∀ x, θ₁ (d x) = d' (θ₀ x))
    (hw : w.toRingHom.Flat) (h : Module.Flat k (A₁ ⧸ LinearMap.range d)) :
    Module.Flat k (B₁ ⧸ LinearMap.range d') := by
  let := w.toRingHom.toAlgebra
  obtain ⟨f₀, hf₀, hb₀⟩ := baseChange_of_pushout (R' := R') _ _ _ h₀
  obtain ⟨f₁, hf₁, hb₁⟩ := baseChange_of_pushout (R' := R') _ _ _ h₁
  let := μ₀.toRingHom.toAlgebra
  let := μ₁.toRingHom.toAlgebra
  let := ν₀.toRingHom.toAlgebra
  let := ν₁.toRingHom.toAlgebra
  let := (ν₀.toRingHom.comp w.toRingHom).toAlgebra
  let := (ν₁.toRingHom.comp w.toRingHom).toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algebraMap_eq' w.comp_algebraMap.symm
  have : IsScalarTower k R A₀ := IsScalarTower.of_algebraMap_eq' μ₀.comp_algebraMap.symm
  have : IsScalarTower k R A₁ := IsScalarTower.of_algebraMap_eq' μ₁.comp_algebraMap.symm
  have : IsScalarTower k R' B₀ := IsScalarTower.of_algebraMap_eq' ν₀.comp_algebraMap.symm
  have : IsScalarTower k R' B₁ := IsScalarTower.of_algebraMap_eq' ν₁.comp_algebraMap.symm
  have : IsScalarTower R R' B₀ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' B₁ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k R B₁ := IsScalarTower.of_algebraMap_eq'
    ((ν₁.comp w).comp_algebraMap.symm)
  have : Module.Flat R R' := hw
  let D : A₀ →ₗ[R] A₁ := { d with map_smul' := fun r x => hd r x }
  let D' : B₀ →ₗ[R'] B₁ := { d' with map_smul' := fun r x => hd' r x }
  obtain ⟨g, hg⟩ := coker_baseChange D D' f₀ f₁ hb₀ hb₁ fun x => by
    rw [hf₀, hf₁]
    exact hθ x
  rw [flat_range d' D' fun _ => rfl]
  have := (flat_range d D fun _ => rfl).mp h
  exact flat_baseChange g hg

/-- Flatness of a cokernel can be tested after localizing the residue algebra
at a family of elements which generates the unit ideal. -/
theorem coker_flat_of_span (s : Set R) (hs : Ideal.span s = ⊤) (μ₀ : R →ₐ[k] A₀) (μ₁ : R →ₐ[k] A₁)
    (d : A₀ →ₗ[k] A₁) (hd : Semi μ₀.toRingHom μ₁.toRingHom d)
    (h : ∀ r : s, ∃ (B₀ B₁ : Type u) (_ : CommRing B₀) (_ : CommRing B₁) (_ : Algebra k B₀)
      (_ : Algebra k B₁) (ν₀ : Localization.Away r.val →ₐ[k] B₀) (ν₁ : Localization.Away r.val →ₐ[k] B₁)
      (θ₀ : A₀ →+* B₀) (θ₁ : A₁ →+* B₁) (d' : B₀ →ₗ[k] B₁),
      IsPushout (CommRingCat.ofHom (algebraMap R (Localization.Away r.val)))
        (CommRingCat.ofHom μ₀.toRingHom) (CommRingCat.ofHom ν₀.toRingHom) (CommRingCat.ofHom θ₀) ∧
      IsPushout (CommRingCat.ofHom (algebraMap R (Localization.Away r.val)))
        (CommRingCat.ofHom μ₁.toRingHom) (CommRingCat.ofHom ν₁.toRingHom) (CommRingCat.ofHom θ₁) ∧
      Semi ν₀.toRingHom ν₁.toRingHom d' ∧ (∀ x, θ₁ (d x) = d' (θ₀ x)) ∧
      Module.Flat k (B₁ ⧸ LinearMap.range d')) :
    Module.Flat k (A₁ ⧸ LinearMap.range d) := by
  let := μ₀.toRingHom.toAlgebra
  let := μ₁.toRingHom.toAlgebra
  have : IsScalarTower k R A₀ := IsScalarTower.of_algebraMap_eq' μ₀.comp_algebraMap.symm
  have : IsScalarTower k R A₁ := IsScalarTower.of_algebraMap_eq' μ₁.comp_algebraMap.symm
  let D : A₀ →ₗ[R] A₁ := { d with map_smul' := fun r x => hd r x }
  rw [flat_range d D fun _ => rfl]
  have key (r : s) : ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Module R M)
      (_ : IsScalarTower k R M) (g : (A₁ ⧸ LinearMap.range D) →ₗ[R] M),
      IsLocalizedModule.Away r.val g ∧ Module.Flat k M := by
    obtain ⟨B₀, B₁, _, _, _, _, ν₀, ν₁, θ₀, θ₁, d', h₀, h₁, hd', hθ, hf⟩ := h r
    obtain ⟨f₀, hf₀, hb₀⟩ := baseChange_of_pushout _ _ _ h₀
    obtain ⟨f₁, hf₁, hb₁⟩ := baseChange_of_pushout _ _ _ h₁
    let L := Localization.Away r.val
    let := ν₀.toRingHom.toAlgebra
    let := ν₁.toRingHom.toAlgebra
    let := (ν₀.toRingHom.comp (algebraMap R L)).toAlgebra
    let := (ν₁.toRingHom.comp (algebraMap R L)).toAlgebra
    have : IsScalarTower k L B₀ := IsScalarTower.of_algebraMap_eq' ν₀.comp_algebraMap.symm
    have : IsScalarTower k L B₁ := IsScalarTower.of_algebraMap_eq' ν₁.comp_algebraMap.symm
    have : IsScalarTower R L B₀ := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower R L B₁ := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower k R B₁ := IsScalarTower.of_algebraMap_eq'
      ((ν₁.comp (IsScalarTower.toAlgHom k R L)).comp_algebraMap.symm)
    let D' : B₀ →ₗ[L] B₁ := { d' with map_smul' := fun r x => hd' r x }
    obtain ⟨g, hg⟩ := coker_baseChange D D' f₀ f₁ hb₀ hb₁ fun x => by
      rw [hf₀, hf₁]
      exact hθ x
    exact ⟨B₁ ⧸ LinearMap.range D', inferInstance, inferInstance, inferInstance, inferInstance, g,
      (isLocalizedModule_iff_isBaseChange (Submonoid.powers r.val) L g).mpr hg,
      (flat_range d' D' fun _ => rfl).mp hf⟩
  choose M _ _ _ _ g hg hf using key
  exact Module.flat_of_isLocalized_span (R := k) R (A₁ ⧸ LinearMap.range D) s hs M g hf

private theorem term_flat {R' B : Type u} [CommRing R'] [CommRing B] [Algebra k R'] [Algebra k B]
    (w : R →ₐ[k] R') (μ : R →ₐ[k] A₀) (ν : R' →ₐ[k] B) (θ : A₀ →+* B)
    (h : IsPushout (CommRingCat.ofHom w.toRingHom) (CommRingCat.ofHom μ.toRingHom)
      (CommRingCat.ofHom ν.toRingHom) (CommRingCat.ofHom θ))
    (hw : w.toRingHom.Flat) (hA : Module.Flat k A₀) : Module.Flat k B := by
  let := w.toRingHom.toAlgebra
  obtain ⟨f, _, hf⟩ := baseChange_of_pushout (R' := R') _ _ _ h
  let := μ.toRingHom.toAlgebra
  let := ν.toRingHom.toAlgebra
  let := (ν.toRingHom.comp w.toRingHom).toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algebraMap_eq' w.comp_algebraMap.symm
  have : IsScalarTower k R A₀ := IsScalarTower.of_algebraMap_eq' μ.comp_algebraMap.symm
  have : IsScalarTower k R' B := IsScalarTower.of_algebraMap_eq' ν.comp_algebraMap.symm
  have : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' ((ν.comp w).comp_algebraMap.symm)
  have : Module.Flat R R' := hw
  exact flat_baseChange f hf

/-- A pushout square of rings presents a base change of modules. -/
theorem scalar_baseChange {k' B : Type u} [CommRing k'] [CommRing B] [Algebra k k']
    [Algebra k' B] [Algebra k B] [IsScalarTower k k' B] (θ : A₀ →+* B)
    (h : IsPushout (CommRingCat.ofHom (algebraMap k k')) (CommRingCat.ofHom (algebraMap k A₀))
      (CommRingCat.ofHom (algebraMap k' B)) (CommRingCat.ofHom θ)) :
    ∃ f : A₀ →ₗ[k] B, (∀ x, f x = θ x) ∧ IsBaseChange k' f := by
  let := θ.toAlgebra
  have : IsScalarTower k A₀ B := IsScalarTower.of_algebraMap_eq'
    ((IsScalarTower.algebraMap_eq k k' B).trans (congrArg CommRingCat.Hom.hom h.w))
  have hp : Algebra.IsPushout k k' A₀ B := CommRingCat.isPushout_iff_isPushout.mp h
  exact ⟨_, fun _ => rfl, hp.out⟩

/-- Flatness of terms and cokernels after ordinary extension of the base. -/
private theorem scalar_flat {k' B₀ B₁ : Type u} [CommRing k'] [CommRing B₀] [CommRing B₁]
    [Algebra k' B₀] [Algebra k' B₁] (ρ : k →+* k') (θ₀ : A₀ →+* B₀) (θ₁ : A₁ →+* B₁)
    (h₀ : IsPushout (CommRingCat.ofHom ρ) (CommRingCat.ofHom (algebraMap k A₀))
      (CommRingCat.ofHom (algebraMap k' B₀)) (CommRingCat.ofHom θ₀))
    (h₁ : IsPushout (CommRingCat.ofHom ρ) (CommRingCat.ofHom (algebraMap k A₁))
      (CommRingCat.ofHom (algebraMap k' B₁)) (CommRingCat.ofHom θ₁))
    (d : A₀ →ₗ[k] A₁) (d' : B₀ →ₗ[k'] B₁) (hθ : ∀ x, θ₁ (d x) = d' (θ₀ x)) :
    (Module.Flat k A₁ → Module.Flat k' B₁) ∧
    (Module.Flat k (A₁ ⧸ LinearMap.range d) → Module.Flat k' (B₁ ⧸ LinearMap.range d')) := by
  let := ρ.toAlgebra
  let := ((algebraMap k' B₀).comp ρ).toAlgebra
  let := ((algebraMap k' B₁).comp ρ).toAlgebra
  have : IsScalarTower k k' B₀ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k k' B₁ := IsScalarTower.of_algebraMap_eq' rfl
  have hb₀ := scalar_baseChange θ₀ h₀
  have hb₁ := scalar_baseChange θ₁ h₁
  obtain ⟨f₀, hf₀, hb₀⟩ := hb₀
  obtain ⟨f₁, hf₁, hb₁⟩ := hb₁
  constructor
  · intro
    exact Module.Flat.isBaseChange k k' A₁ B₁ hb₁
  · intro
    obtain ⟨g, hg⟩ := coker_baseChange d d' f₀ f₁ hb₀ hb₁ fun x => by
      rw [hf₀, hf₁]
      exact hθ x
    exact Module.Flat.isBaseChange k k' _ _ hg

end Rings

section Families

variable {T : Type u} [CommRing T] {H : Ideal T} {p : Nat.Primes} [Fact p.val.Prime]
    [DeltaRing p.val T] {R R' : CommAlgCat.{u} (T ⧸ H)} {I I' : Type u} {v : I → R} {v' : I' → R'}

/-- The marking as a map of algebras over the residue ring. -/
@[expose] def markAlg {C : CommAlgCat.{u} T} (X : RelativeMark p R C) : R →ₐ[T ⧸ H] Fibre H C :=
  { mark X with
    commutes' := fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact X.over_base a }

private theorem sum_semi {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] (n : ℕ)
    (f : Fin n → A →+* B) (μ : R →+* A) (ν : R →+* B) (d : A → B)
    (hd : ∀ x, d x = ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • f i x) (hf : ∀ i r, f i (μ r) = ν r) :
    Semi μ ν d := by
  intro r x
  rw [hd, hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hf, mul_smul_comm]

private theorem semi (D : Family p v) (n : ℕ) :
    Semi (markAlg (D.atDeg ⦋n⦌).point).toRingHom (markAlg (D.atDeg ⦋n+1⦌).point).toRingHom
      ((fibreComplex H D.rings).d n (n+1)).hom := by
  exact sum_semi (n+2) (fun i => fibreMap H (D.rings.map (SimplexCategory.δ i))) _ _ _
    (fibreComplex_d H D.rings n) fun i r =>
      (((marked_iff (𝟙 R) _ _ _).mpr (D.step_spec (SimplexCategory.δ i)).1).2 r).symm

private theorem differential_comm {L M : CosimplicialObject (CommAlgCat.{u} T)} (τ : L ⟶ M) (n : ℕ)
    (x : Fibre H (L.obj ⦋n⦌)) : fibreMap H (τ.app ⦋n+1⦌) (((fibreComplex H L).d n (n+1)).hom x) =
      ((fibreComplex H M).d n (n+1)).hom (fibreMap H (τ.app ⦋n⦌) x) :=
  congrArg (fun k => k.hom x) (((AlgebraicTopology.alternatingCofaceMapComplex _).map
    (Functor.whiskerRight τ (fibre H))).comm n (n+1)).symm

/-- Flat base change of the residue algebra preserves flatness of the terms. -/
theorem terms_flat (w : R ⟶ R') (hw : w.hom.toRingHom.Flat) (D : Family p v) (E : Family p v')
    (τ : D.rings ⟶ E.rings) (hP : ∀ a, IsPushout (CommRingCat.ofHom w.hom.toRingHom)
        (CommRingCat.ofHom (mark (D.atDeg a).point)) (CommRingCat.ofHom (mark (E.atDeg a).point))
        (CommRingCat.ofHom (fibreMap H (τ.app a))))
    (h : ∀ a, Module.Flat (T ⧸ H) (Fibre H (D.rings.obj a))) (a : SimplexCategory) :
    Module.Flat (T ⧸ H) (Fibre H (E.rings.obj a)) :=
  term_flat w.hom (markAlg (D.atDeg a).point) (markAlg (E.atDeg a).point) (fibreMap H (τ.app a))
    (hP a) hw (h a)

/-- Étale base change preserves flatness of the terms and cokernels. -/
theorem flat_etale (w : R ⟶ R') (hw : w.hom.toRingHom.Flat) (D : Family p v) (E : Family p v')
    (τ : D.rings ⟶ E.rings) (hP : ∀ a, IsPushout (CommRingCat.ofHom w.hom.toRingHom)
        (CommRingCat.ofHom (mark (D.atDeg a).point)) (CommRingCat.ofHom (mark (E.atDeg a).point))
        (CommRingCat.ofHom (fibreMap H (τ.app a)))) (h : Flat H D.rings) : Flat H E.rings := by
  constructor
  · intro n
    exact term_flat w.hom (markAlg (D.atDeg ⦋n⦌).point) (markAlg (E.atDeg ⦋n⦌).point) _
      (hP ⦋n⦌) hw (h.1 n)
  · intro n
    exact coker_flat w.hom (markAlg (D.atDeg ⦋n⦌).point) (markAlg (D.atDeg ⦋n+1⦌).point)
      (markAlg (E.atDeg ⦋n⦌).point) (markAlg (E.atDeg ⦋n+1⦌).point) _ _ (hP ⦋n⦌) (hP ⦋n+1⦌)
      ((fibreComplex H D.rings).d n (n+1)).hom ((fibreComplex H E.rings).d n (n+1)).hom
      (semi D n) (semi E n) (differential_comm τ n) hw (h.2 n)

/-- Flatness of the cokernels is local on the residue algebra. -/
theorem flat_of_cover (s : Set R) (hs : Ideal.span s = ⊤) (D : Family p v)
    (hD : ∀ a, Module.Flat (T ⧸ H) (Fibre H (D.rings.obj a)))
    (h : ∀ r : s, ∃ (J : Type u) (v' : J → CommAlgCat.of (T ⧸ H) (Localization.Away r.val))
      (E : Family p v') (τ : D.rings ⟶ E.rings),
      (∀ a, IsPushout (CommRingCat.ofHom (algebraMap R (Localization.Away r.val)))
        (CommRingCat.ofHom (mark (D.atDeg a).point)) (CommRingCat.ofHom (mark (E.atDeg a).point))
        (CommRingCat.ofHom (fibreMap H (τ.app a)))) ∧ Flat H E.rings) : Flat H D.rings := by
  refine ⟨fun n => hD ⦋n⦌, fun n => ?_⟩
  refine coker_flat_of_span s hs (markAlg (D.atDeg ⦋n⦌).point) (markAlg (D.atDeg ⦋n+1⦌).point)
    ((fibreComplex H D.rings).d n (n+1)).hom (semi D n) fun r => ?_
  obtain ⟨J, v', E, τ, hP, hE⟩ := h r
  exact ⟨Fibre H (E.rings.obj ⦋n⦌), Fibre H (E.rings.obj ⦋n+1⦌), inferInstance, inferInstance,
    inferInstance, inferInstance, markAlg (E.atDeg ⦋n⦌).point, markAlg (E.atDeg ⦋n+1⦌).point,
    _, _, ((fibreComplex H E.rings).d n (n+1)).hom, hP ⦋n⦌, hP ⦋n+1⦌, semi E n,
    differential_comm τ n, hE.2 n⟩

section Change

variable {S : Type u} [CommRing S] [DeltaRing p.val S] {K : Ideal S} {Y : CommAlgCat.{u} (S ⧸ K)}
    {b : T →+* S}

/-- The closed fibre of a base changed object is the base change over the
residue rings. -/
theorem fibre_isPushout (F : Change p b R Y) {C : CommAlgCat.{u} T} {C' : CommAlgCat.{u} S}
    (X : RelativeMark p R C) (Z : RelativeMark p Y C') (i : C →+* C') (hi : F.Over X Z i)
    (h : IsPushout (CommRingCat.ofHom F.u) (CommRingCat.ofHom (mark X)) (CommRingCat.ofHom (mark Z))
      (CommRingCat.ofHom (TensorModel.overMap F i hi.1))) :
    IsPushout (CommRingCat.ofHom (Ideal.quotientMap K b (Ideal.map_le_iff_le_comap.mp F.ideal.le)))
      (CommRingCat.ofHom (algebraMap (T ⧸ H) (Fibre H C)))
      (CommRingCat.ofHom (algebraMap (S ⧸ K) (Fibre K C')))
      (CommRingCat.ofHom (TensorModel.overMap F i hi.1)) := by
  have s := (TensorModel.residue_pushout F).paste_vert h
  refine s.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) rfl ?_ ?_ rfl
  · exact CommRingCat.hom_ext (markAlg X).comp_algebraMap
  · exact CommRingCat.hom_ext (markAlg Z).comp_algebraMap

private theorem over_comm (F : Change p b R Y) {L : CosimplicialObject (CommAlgCat.{u} T)}
    {M : CosimplicialObject (CommAlgCat.{u} S)} (i : ∀ a, L.obj a →+* M.obj a)
    (hi : ∀ a t, i a (algebraMap T (L.obj a) t) = algebraMap S (M.obj a) (b t))
    (hn : ∀ {a c : SimplexCategory} (θ : a ⟶ c), (i c).comp (L.map θ).hom.toRingHom =
        (M.map θ).hom.toRingHom.comp (i a)) (n : ℕ) (x : Fibre H (L.obj ⦋n⦌)) :
    TensorModel.overMap F (i ⦋n+1⦌) (hi _) (((fibreComplex H L).d n (n+1)).hom x) =
      ((fibreComplex K M).d n (n+1)).hom (TensorModel.overMap F (i ⦋n⦌) (hi _) x) := by
  rw [fibreComplex_d]
  refine Eq.trans ?_ (fibreComplex_d K M n _).symm
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  congr 1
  obtain ⟨x, rfl⟩ := proj_surjective _ x
  exact congrArg (proj K _) (RingHom.congr_fun (hn (SimplexCategory.δ j)) x)

/-- Change of prism preserves flatness of the terms and cokernels. -/
theorem flat_change (F : Change p b R Y) (D : Family p v) {J : Type u} {v' : J → Y} (E : Family p v')
    (i : ∀ a, D.rings.obj a →+* E.rings.obj a)
    (hi : ∀ a, F.Over (D.atDeg a).point (E.atDeg a).point (i a))
    (hn : ∀ {a c : SimplexCategory} (θ : a ⟶ c), (i c).comp (D.rings.map θ).hom.toRingHom =
        (E.rings.map θ).hom.toRingHom.comp (i a))
    (hP : ∀ a, IsPushout (CommRingCat.ofHom F.u) (CommRingCat.ofHom (mark (D.atDeg a).point))
        (CommRingCat.ofHom (mark (E.atDeg a).point))
        (CommRingCat.ofHom (TensorModel.overMap F (i a) (hi a).1)))
    (h : Flat H D.rings) : Flat K E.rings := by
  have hs (a) := fibre_isPushout F _ _ (i a) (hi a) (hP a)
  constructor
  · intro n
    exact (scalar_flat _ _ _ (hs ⦋n⦌) (hs ⦋n⦌) 0 0 (fun _ => by simp)).1 (h.1 n)
  · intro n
    exact (scalar_flat _ _ _ (hs ⦋n⦌) (hs ⦋n+1⦌) ((fibreComplex H D.rings).d n (n+1)).hom
      ((fibreComplex K E.rings).d n (n+1)).hom
      (over_comm F i (fun a => (hi a).1) hn n)).2 (h.2 n)

end Change

end Families

end Masullo.ADIV.PrimeComparison.FlatCokernels
