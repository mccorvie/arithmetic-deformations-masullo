module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineTate_Cofiber
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineTate_Reduction

/-!
# The cofibre of a unit with two-step reduction

Complete, Theorem II.3.8.1.2, p. 207 (proof). Let `φ : R → S` be as in
`ProjectiveLineTate_Reduction`, let `C ∈ D(R)` have finite cohomology and let `η : R → C` be a map
whose reduction generates `H⁰(C ⊗ᴸ S)` freely. If the other cohomology of `C ⊗ᴸ S` is free of rank
one in degree two, the cofibre of `η`, shifted by two, is isomorphic to `R` in degree zero. The
comparison of a split unit with a given generator of degree zero is in `exists_unit_smul`.
-/

public section
noncomputable section

namespace Masullo.ADIV.ProjectiveLineTate

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ModuleCat
open Masullo.PartII.Chapter2 CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u

section Split

variable {S : Type u} [CommRing S]

/-- The class of a scalar multiple of a map. -/
theorem unitValue_smul {T : DerivedCategory (ModuleCat.{u} S)} (a : S)
    (f : (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S) ⟶ T) :
    unitValue (a • f) = a • unitValue f := by
  have := DerivedCategory.homologyFunctor_linear (R := S) (C := ModuleCat.{u} S) 0
  have h : DerivedCategory.homologyFromSingle (ModuleCat.of S S) T 0 (a • f) =
      a • DerivedCategory.homologyFromSingle (ModuleCat.of S S) T 0 f := by
    rw [DerivedCategory.homologyFromSingle_apply, DerivedCategory.homologyFromSingle_apply,
      Functor.map_smul, Linear.comp_smul]
  exact congrArg (fun g => g.hom (1 : S)) h

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). Let `u : S → F` have a retraction and let
`d : S → E` generate `H⁰(E)` freely. Under every isomorphism `F ≅ E` the map `u` becomes a unit
multiple of `d`. -/
theorem exists_unit_smul {F E : DerivedCategory (ModuleCat.{u} S)}
    (u : (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S) ⟶ F)
    (ρ : F ⟶ (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S))
    (h : u ≫ ρ = 𝟙 _) (φ : F ≅ E)
    (d : (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S) ⟶ E)
    (hd : Function.Bijective fun c : S => c • unitValue d) :
    ∃ a : Sˣ, u ≫ φ.hom = (a : S) • d := by
  obtain ⟨a, ha⟩ := hd.2 (unitValue (u ≫ φ.hom))
  let t := φ.inv ≫ ρ
  have ht : (u ≫ φ.hom) ≫ t = 𝟙 _ := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, h]
  have hg : Function.Bijective fun c : S => c • unitValue
      (𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S))) :=
    (isIso_homology_zero_iff _).mp inferInstance
  let m := ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) 0).map t).hom
  obtain ⟨b, hb⟩ := hg.2 (m (unitValue d))
  have hab : a * b = 1 := hg.1 (by
    refine (mul_smul a b _).trans ((congrArg (a • ·) hb).trans ?_)
    refine (map_smul m a _).symm.trans ((congrArg m ha).trans ?_)
    refine (unitValue_comp _ _).symm.trans ((congrArg unitValue ht).trans (one_smul S _).symm))
  refine ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, (unitValue_bijective E).1 ?_⟩
  exact ha.symm.trans (unitValue_smul a d).symm

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). In the situation of `exists_unit_smul` the
isomorphism can be multiplied by a unit of `S` so that it carries `u` to `d`. -/
theorem exists_iso_comp_eq {F E : DerivedCategory (ModuleCat.{u} S)}
    (u : (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S) ⟶ F)
    (φ : F ≅ E)
    (d : (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S) ⟶ E)
    (a : Sˣ) (h : u ≫ φ.hom = (a : S) • d) :
    ∃ ψ : F ≅ E, u ≫ ψ.hom = d ∧ φ.hom = (a : S) • ψ.hom := by
  let m : E ≅ E :=
    { hom := ((a⁻¹ : Sˣ) : S) • 𝟙 E
      inv := (a : S) • 𝟙 E
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, Units.inv_mul,
          one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, Units.mul_inv,
          one_smul] }
  have hm {Z : DerivedCategory (ModuleCat.{u} S)} (g : Z ⟶ E) :
      g ≫ m.hom = ((a⁻¹ : Sˣ) : S) • g := (Linear.comp_smul _ _ _ _ _ _).trans (by
    rw [Category.comp_id])
  refine ⟨φ ≪≫ m, ?_, ?_⟩
  · rw [Iso.trans_hom, ← Category.assoc, hm, h, smul_smul, Units.inv_mul, one_smul]
  · rw [Iso.trans_hom, hm, smul_smul, Units.mul_inv, one_smul]

end Split

section Lift

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}

/-- The reduction of a map out of the base ring, and its effect on cohomology in degree zero. -/
private theorem plg_isIso {C : DerivedCategory (ModuleCat.{u} R)}
    (η : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) ⟶ C)
    (h : Function.Bijective fun c : S =>
      c • unitValue ((scalarIso φ).inv ≫ (derivedBaseChange φ).map η)) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) 0).map
      ((derivedBaseChange φ).map η)) := by
  have h₁ := (isIso_homology_zero_iff _).mpr h
  rw [Functor.map_comp] at h₁
  exact (isIso_comp_left_iff _ _).mp h₁

variable {C K : DerivedCategory (ModuleCat.{u} R)}
  {η : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) ⟶ C}
  {j : C ⟶ K} {δ : K ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
    (ModuleCat.of R R))⟦(1 : ℤ)⟧}

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The reduction of the cofibre of `η` has the
cohomology of the reduction of `C` in degree two. -/
theorem isIso_reduction_cofiber
    (hT : Triangle.mk η j δ ∈ distTriang (DerivedCategory (ModuleCat.{u} R)))
    (hη : Function.Bijective fun c : S =>
      c • unitValue ((scalarIso φ).inv ≫ (derivedBaseChange φ).map η)) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) 2).map
      ((derivedBaseChange φ).map j)) ∧
    ((∀ i, i ≠ 0 → i ≠ 2 → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj
      ((derivedBaseChange φ).obj C))) → ∀ i, i ≠ 2 → IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} S) i).obj ((derivedBaseChange φ).obj K))) := by
  let D := totalDerivedExtensionScalars.{u, u, 0} φ
  have h := D.functor.map_distinguished _ hT
  have h₀ (i : ℤ) (hi : i ≠ 0) : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj
      (D.functor.mapTriangle.obj (Triangle.mk η j δ)).obj₁) :=
    (isZero_homology_single (ModuleCat.of S S) i hi).of_iso
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).mapIso (scalarIso φ))
  have h₁ : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) 0).map
      (D.functor.mapTriangle.obj (Triangle.mk η j δ)).mor₁) := plg_isIso η hη
  have h₂ := isIso_cofiber h h₀ inferInstance
  refine ⟨h₂ 2 two_ne_zero, fun hz i hi => ?_⟩
  by_cases h₃ : i = 0
  · subst h₃
    exact isZero_cofiber h h₀ inferInstance
  · have := h₂ i h₃
    exact (hz i h₃ hi).of_iso (asIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).map
      (D.functor.mapTriangle.obj (Triangle.mk η j δ)).mor₂)).symm

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The cofibre of `η` has cohomology only in
degree two. -/
theorem isZero_homology_cofiber [IsNoetherianRing R] (hφ : Function.Surjective φ) {s : R}
    (hs : RingHom.ker φ = Ideal.span {s}) (hr : s = 0 ∨ IsLeftRegular s)
    (hj : s ∈ Ring.jacobson R)
    (hT : Triangle.mk η j δ ∈ distTriang (DerivedCategory (ModuleCat.{u} R)))
    (hf : ∀ i, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj C))
    (hη : Function.Bijective fun c : S =>
      c • unitValue ((scalarIso φ).inv ≫ (derivedBaseChange φ).map η))
    (hz : ∀ i, i ≠ 0 → i ≠ 2 → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj
      ((derivedBaseChange φ).obj C)))
    (i : ℤ) (hi : i ≠ 2) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K) :=
  isZero_of_reduction hφ hs K hr hj i (finite_cofiber hT hf i)
    ((isIso_reduction_cofiber hT hη).2 hz i hi)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). A generator of `H²(C ⊗ᴸ S)` lifts to
`H²` of the cofibre of `η`, and every lift generates a free module of rank one. -/
theorem exists_generator_cofiber [IsNoetherianRing R] (hφ : Function.Surjective φ) {s : R}
    (hs : RingHom.ker φ = Ideal.span {s}) (hr : s = 0 ∨ IsLeftRegular s)
    (hj : s ∈ Ring.jacobson R)
    (hT : Triangle.mk η j δ ∈ distTriang (DerivedCategory (ModuleCat.{u} R)))
    (hf : ∀ i, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj C))
    (hη : Function.Bijective fun c : S =>
      c • unitValue ((scalarIso φ).inv ≫ (derivedBaseChange φ).map η))
    (hz : ∀ i, i ≠ 0 → i ≠ 2 → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj
      ((derivedBaseChange φ).obj C)))
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{u} S) 2).obj ((derivedBaseChange φ).obj C))
    (hy : Function.Bijective fun c : S => c • y) :
    (∃ x, (reductionMap φ K 2).hom x = ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) 2).map
      ((derivedBaseChange φ).map j)).hom y) ∧
    ∀ x, (reductionMap φ K 2).hom x = ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) 2).map
      ((derivedBaseChange φ).map j)).hom y → Function.Bijective fun r : R => r • x := by
  have h₀ := isZero_homology_cofiber hφ hs hr hj hT hf hη hz
  have h₁ := (isIso_reduction_cofiber hT hη).1
  refine ⟨reductionMap_surjective hφ hs K hr 2 (h₀ 3 (by decide)) _, fun x hx => ?_⟩
  refine bijective_lift hφ hs K hr hj 1 (finite_cofiber hT hf 2)
    ((isIso_reduction_cofiber hT hη).2 hz 1 (by decide)) x _ hx ?_
  let m := ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) 2).map ((derivedBaseChange φ).map j))
  have h : (fun c : S => c • m.hom y) = m.hom ∘ fun c : S => c • y :=
    funext fun c => (map_smul m.hom c y).symm
  exact h ▸ ((ConcreteCategory.isIso_iff_bijective m).mp h₁).comp hy

end Lift

section Shift

variable {R : Type u} [CommRing R]

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. An object with cohomology only in degree two, free
of rank one there, is the base ring in degree zero after the shift by two. The isomorphism sends `1`
to the given generator. -/
theorem exists_iso_shift {K : DerivedCategory (ModuleCat.{u} R)}
    (hK : ∀ i, i ≠ 2 → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K))
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 2).obj K)
    (hx : Function.Bijective fun r : R => r • x) :
    ∃ e : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) ≅ K⟦(2 : ℤ)⟧,
      (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).shiftIso 2 0 2 (by norm_num)).hom.app
        K).hom (unitValue e.hom) = x := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0
  let m := (H.shiftIso 2 0 2 (by norm_num)).app K
  obtain ⟨g, hg⟩ := (unitValue_bijective (K⟦(2 : ℤ)⟧)).2 (m.inv.hom x)
  have hgx : m.hom.hom (unitValue g) = x :=
    (congrArg m.hom.hom hg).trans (ConcreteCategory.congr_hom m.inv_hom_id x)
  have : IsIso g := by
    refine isIso_of_unitValue (fun i hi => ?_) g ?_
    · exact (hK (i + 2) (by omega)).of_iso ((H.shiftIso 2 i (i + 2) (by omega)).app K)
    · rw [hg]
      have h : (fun r : R => r • m.inv.hom x) = m.inv.hom ∘ fun r : R => r • x :=
        funext fun r => (map_smul m.inv.hom r x).symm
      exact h ▸ ((ConcreteCategory.isIso_iff_bijective m.inv).mp inferInstance).comp hx
  exact ⟨asIso g, hgx⟩

end Shift

end Masullo.ADIV.ProjectiveLineTate
