module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Localization
import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Patch_Imports

/-! # Patching sections on the rings at finite precision -/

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

theorem add (ha : Base p a) (x y) : a (x+y) = a x + a y := by
  obtain ⟨b,h⟩ := ha.hom
  rw [← h, ← h, ← h]
  exact b.hom.map_add _ _

theorem smul (ha : Base p a) (r : R) (x) : a (r • x) = p r • a x := by
  obtain ⟨b,h⟩ := ha.hom
  rw [← h, ← h]
  exact b.hom.map_smul _ _

theorem kill (ha : Base p a) (r : R) (hp : letI := p.toAlgebra; IsLocalization.Away r S)
    (x y : M) (h : a x = a y) : ∃ n : ℕ, r ^ n • x = r ^ n • y := by
  let := p.toAlgebra
  have : IsLocalization.Away r S := hp
  obtain ⟨e,he⟩ := ha
  have ht : gen p x = gen p y := e.toLinearEquiv.injective
    ((he x).trans (h.trans (he y).symm))
  obtain ⟨⟨z,n,hn⟩,hz⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers r)
    (TensorProduct.mk R S M 1) (x₁ := x) (x₂ := y)).mp ht
  subst z
  exact ⟨n,hz⟩

theorem clear (ha : Base p a) (r : R) (hp : letI := p.toAlgebra; IsLocalization.Away r S)
    (y : N) : ∃ (n : ℕ) (x : M), a x = p (r ^ n) • y := by
  let := p.toAlgebra
  have : IsLocalization.Away r S := hp
  obtain ⟨e,he⟩ := ha
  obtain ⟨z,rfl⟩ := e.toLinearEquiv.surjective y
  obtain ⟨⟨x,u⟩,h⟩ := IsLocalizedModule.surj (Submonoid.powers r)
    (TensorProduct.mk R S M 1) z
  obtain ⟨v,n,hn⟩ := u
  subst v
  refine ⟨n,x,(he x).symm.trans ?_⟩
  change e.hom (gen p x) = p (r ^ n) • e.hom z
  rw [← map_smul]
  exact congrArg e.hom h.symm

variable {ι : Type} (r : ι → R) {B : ι → CommRingCat.{0}}
  (p : ∀ i, R →+* B i) {D : ∀ i, ModuleCat.{0} (B i)}
  (b : ∀ i, M → D i)

/-- Local sections agree on intersections if clearing a denominator
on one open gives the same section on every other open where the
denominator is inverted. -/
@[expose] def Matching (y : ∀ i, D i) : Prop :=
  ∀ i j n x, b i x = p i (r i ^ (n : ℕ)) • y i →
    ∃ m : ℕ, p j (r i ^ m) • b j x = p j (r i ^ m) • (p j (r i ^ n) • y j)

private def denominators (hb : ∀ i, Base (p i) (b i)) (y : ∀ i, D i) : Ideal R where
  carrier := {u | ∃ x, ∀ i, b i x = p i u • y i}
  zero_mem' := by
    refine ⟨0,fun i => ?_⟩
    have e := smul (hb i) 0 0
    rw [zero_smul, map_zero, zero_smul] at e
    rw [e, map_zero, zero_smul]
  add_mem' := by
    rintro u v ⟨x,hx⟩ ⟨z,hz⟩
    exact ⟨x+z,fun i => by rw [add (hb i),hx,hz,map_add,add_smul]⟩
  smul_mem' := by
    rintro u v ⟨x,hx⟩
    exact ⟨u • x,fun i => by rw [smul (hb i),hx,smul_eq_mul,map_mul,mul_smul]⟩

theorem glue [Fintype ι] (hr : Ideal.span (Set.range r) = ⊤)
    (hp : ∀ i, letI := (p i).toAlgebra
               IsLocalization.Away (r i) (B i))
    (hb : ∀ i, Base (p i) (b i)) (y : ∀ i, D i) (hy : Matching r p b y) :
    ∃ x, ∀ i, b i x = y i := by
  let I := denominators p b hb y
  have hi : (1 : R) ∈ I := by
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem I _ hr _ ?_
    rintro ⟨_,i,rfl⟩
    obtain ⟨n,x,hx⟩ := clear (hb i) (r i) (hp i) (y i)
    choose m hm using fun j => hy i j n x hx
    let k := Finset.univ.sup m
    refine ⟨k+n,r i ^ k • x,fun j => ?_⟩
    have hle : m j ≤ k := Finset.le_sup (s := Finset.univ) (f := m) (Finset.mem_univ j)
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hle
    change b j (r i ^ k • x) = p j (r i ^ (k+n) • (1 : R)) • y j
    rw [smul (hb j),smul_eq_mul,mul_one,pow_add,map_mul,mul_smul,ha,Nat.add_comm (m j),
      pow_add,map_mul,mul_smul,mul_smul,hm j]
  obtain ⟨x,hx⟩ := hi
  exact ⟨x,fun i => by rw [hx,map_one,one_smul]⟩

theorem unique (hr : Ideal.span (Set.range r) = ⊤)
    (hp : ∀ i, letI := (p i).toAlgebra
               IsLocalization.Away (r i) (B i))
    (hb : ∀ i, Base (p i) (b i)) (x y : M) (e : ∀ i, b i x = b i y) : x = y := by
  apply sub_eq_zero.mp
  apply (Submodule.mem_bot R).mp
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hr _ ?_
  rintro ⟨_,i,rfl⟩
  obtain ⟨n,hn⟩ := kill (hb i) (r i) (hp i) x y (e i)
  exact ⟨n, (Submodule.mem_bot R).mpr ((smul_sub _ _ _).trans (sub_eq_zero.mpr hn))⟩

theorem loc (r : R) :
    letI := (algebraMap R (Localization.Away r)).toAlgebra
    IsLocalization.Away r (Localization.Away r) := by
  rw [toAlgebra_algebraMap]
  infer_instance

end Patch
end Masullo.Complete.Crystals.EtaleDescent
