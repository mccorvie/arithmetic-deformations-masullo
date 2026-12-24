module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Patch
import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Projective_Imports

/-! # Descent of finite projectivity and detection of scalar extension -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Patch
open ModuleCat
open scoped TensorProduct
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {M : ModuleCat.{0} R} {N : ModuleCat.{0} S} {P : ModuleCat.{0} T}
    {p : R →+* S} {a : M → N}

/-- Clearing denominators and equality after multiplying by a power
give the ordinary scalar extension property. -/
theorem base_local (r : R) (hp : letI := p.toAlgebra; IsLocalization.Away r S)
    (ha : ∀ x y, a (x+y) = a x + a y) (hs : ∀ z x, a (z • x) = p z • a x)
    (hc : ∀ y, ∃ (n : ℕ) (x : M), a x = p (r ^ n) • y)
    (hk : ∀ x y, a x = a y → ∃ n : ℕ, r ^ n • x = r ^ n • y) :
    Base p a := by
  let := p.toAlgebra
  have : IsLocalization.Away r S := hp
  let := Module.compHom N p
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let b : M →ₗ[R] N := { toFun := a, map_add' := ha, map_smul' := hs }
  have : IsLocalizedModule (Submonoid.powers r) b := by
    constructor
    · intro u
      apply (Module.End.isUnit_iff _).mpr
      exact (IsLocalization.map_units S u).smul_bijective (β := N)
    · intro y
      obtain ⟨n,x,hx⟩ := hc y
      exact ⟨(x,⟨r^n,n,rfl⟩),hx.symm⟩
    · intro x y h
      obtain ⟨n,hn⟩ := hk x y h
      exact ⟨⟨r^n,n,rfl⟩,hn⟩
  have e := IsLocalizedModule.isBaseChange (Submonoid.powers r) S b
  exact ⟨e.equiv.toModuleIso,fun x => (e.equiv_tmul 1 x).trans (one_smul S _)⟩

private theorem finite_tensor (M : ModuleCat.{0} R) (p : R →+* S) {N : ModuleCat.{0} S}
    (a : M → N) (hb : Base p a) (hf : Step.FP N) :
    letI := p.toAlgebra
    Step.FP (ModuleCat.of S (TensorProduct R S M)) := by
  let := p.toAlgebra
  obtain ⟨h₁,h₂⟩ := hf
  let e := hb.choose.toLinearEquiv.symm
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

private theorem finite_of_tensor (M : ModuleCat.{0} R) (s : Set R) (hs : Ideal.span s = ⊤)
    (B : s → Type) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    [∀ i, IsLocalization.Away i.val (B i)]
    (h : ∀ i, Step.FP (ModuleCat.of (B i) (TensorProduct R (B i) M))) :
    Step.FP M := by
  let N := fun i => TensorProduct R (B i) M
  let b := fun i => TensorProduct.mk R (B i) M 1
  have hf (i) : Module.Finite (B i) (N i) := (h i).1
  have hq (i) : Module.Projective (B i) (N i) := (h i).2
  have ht (i) : Module.Flat R (N i) := by
    have : Module.Flat R (B i) := IsLocalization.flat (B i) (Submonoid.powers i.val)
    have : Module.Flat (B i) (N i) := Module.Flat.of_projective
    exact Module.Flat.trans R (B i) (N i)
  have : Module.Flat R M := Module.flat_of_isLocalized_span R M s hs N b ht
  have : Module.FinitePresentation R M :=
    Module.FinitePresentation.of_localizationSpan' (Rₚ := B) s hs b
      (fun i => Module.finitePresentation_of_projective (B i) (N i))
  exact ⟨inferInstance,Module.Flat.projective_of_finitePresentation⟩

/-- Finite projectivity can be checked on any finite principal cover. -/
theorem finite (M : ModuleCat.{0} R) {ι : Type} (r : ι → R)
    (hr : Ideal.span (Set.range r) = ⊤) (B : ι → CommRingCat.{0})
    (p : ∀ i, R →+* B i) (hp : ∀ i, letI := (p i).toAlgebra; IsLocalization.Away (r i) (B i))
    (N : ∀ i, ModuleCat.{0} (B i)) (a : ∀ i, M → N i)
    (hb : ∀ i, Base (p i) (a i)) (hf : ∀ i, Step.FP (N i)) : Step.FP M := by
  let u := fun x : Set.range r => x.property.choose
  let C := fun x : Set.range r => ↥(B (u x))
  let : ∀ x, CommRing (C x) := fun x => inferInstanceAs (CommRing (B (u x)))
  let : ∀ x, Algebra R (C x) := fun x => (p (u x)).toAlgebra
  have (x : Set.range r) : IsLocalization.Away x.val (C x) := by
    rw [← x.property.choose_spec]
    exact hp _
  exact finite_of_tensor M _ hr C fun x => finite_tensor M _ _ (hb (u x)) (hf _)

private theorem factor {q : S →+* T} {b : N → P} (hb : Base q b)
    (u : M ⟶ (restrictScalars p).obj N)
    (h : Base (q.comp p) (fun x => b (u x))) :
    Base q (fun x => b (((extendRestrictScalarsAdj p).homEquiv M N).symm u x)) := by
  let t := ((extendRestrictScalarsAdj p).homEquiv M N).symm u
  have hv (x : M) : t (gen p x) = u x :=
    congrArg (fun k => k x) (((extendRestrictScalarsAdj p).homEquiv M N).apply_symm_apply u)
  have hg : Base p (gen p (M := M)) := ⟨Iso.refl _,fun _ => rfl⟩
  have hk : Base q (gen q (M := (extendScalars p).obj M)) := ⟨Iso.refl _,fun _ => rfl⟩
  obtain ⟨e,he⟩ := (hg.comp hk rfl).compare h
  obtain ⟨d,hd⟩ := hb
  have ht : (extendScalars q).map t ≫ d.hom = e.hom := by
    refine base_ext (hg.comp hk rfl) _ _ fun x => ?_
    exact (congrArg d.hom (Step.map_gen q t (gen p x))).trans
      ((hd _).trans ((congrArg b (hv x)).trans (he x).symm))
  exact ⟨e,fun x => (congrArg (fun k => k (gen q x)) ht.symm).trans
    ((congrArg d.hom (Step.map_gen q t x)).trans (hd _))⟩

private theorem iso_of_locals {ι : Type} {L : ModuleCat.{0} S} (r : ι → S)
    (hr : Ideal.span (Set.range r) = ⊤) (B : ι → CommRingCat.{0})
    (q : ∀ i, S →+* B i) (hq : ∀ i, letI := (q i).toAlgebra; IsLocalization.Away (r i) (B i))
    (D : ∀ i, ModuleCat.{0} (B i)) (b : ∀ i, N → D i)
    (hb : ∀ i, Base (q i) (b i)) (t : L ⟶ N)
    (h : ∀ i, Base (q i) (fun x => b i (t x))) : IsIso t := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun x y e =>
    unique (M := L) (B := B) (D := D) r q (fun i z => b i (t z)) hr hq h x y (fun i => congrArg (b i) e),fun y => ?_⟩
  change y ∈ LinearMap.range t.hom
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hr _ ?_
  rintro ⟨_,i,rfl⟩
  obtain ⟨n,x,hx⟩ := clear (h i) (r i) (hq i) (b i y)
  obtain ⟨m,hm⟩ := kill (hb i) _ (hq i) (t x) (r i ^ n • y)
    (hx.trans (smul (hb i) _ _).symm)
  refine ⟨m+n,r i ^ m • x,?_⟩
  change t.hom (r i ^ m • x) = r i ^ (m+n) • y
  rw [map_smul,pow_add,mul_smul]
  exact hm

/-- Detect a cartesian arrow by localizing its target over a principal cover. -/
theorem base_of_cover {ι : Type} (r : ι → S)
    (hr : Ideal.span (Set.range r) = ⊤) (B : ι → CommRingCat.{0})
    (q : ∀ i, S →+* B i) (hq : ∀ i, letI := (q i).toAlgebra; IsLocalization.Away (r i) (B i))
    (D : ∀ i, ModuleCat.{0} (B i)) (b : ∀ i, N → D i)
    (hb : ∀ i, Base (q i) (b i)) (u : M ⟶ (restrictScalars p).obj N)
    (h : ∀ i, Base ((q i).comp p) (fun x => b i (u x))) : Base p (fun x => u x : M → N) := by
  apply (base_iff _ _).mpr
  exact iso_of_locals r hr B q hq D b hb _ (fun i => factor (hb i) u (h i))

end Patch
end Masullo.Complete.Crystals.EtaleDescent
