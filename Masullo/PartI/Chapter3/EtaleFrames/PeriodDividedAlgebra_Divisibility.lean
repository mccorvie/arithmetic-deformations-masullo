module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodDividedAlgebra_Weights

/-!
# Divisibility in the inverse image

Paper: Complete I.3.5.3.1, pp. 102–103. The inverse image is characterized by divisibility of both the value and its differential. Degrees below zero require no division, even when bar terms are present.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage

open CategoryTheory HomologicalComplex BarrattEccles Equiv External BEOperations

variable {R : CommRingCat.{0}} {r n : ℕ}
local notation "Op" r => Homogeneous (DGOperad.obj (BE R) r)
local notation "El" K => (Σ i : ℤ, ModuleCat.carrier (HomologicalComplex.X K i))

open Masullo.ADI.Scholze
namespace Integral
variable {A B : BEAlgebra R} {μ : R}

local notation "U" => etaObj μ B.X

/-- Divisibility of the value in a single degree. -/
@[expose] def Divides (μ : R) (f : A ⟶ B) (i : ℤ) (x : A.X.X i) : Prop :=
  ∃ y : B.X.X i, μ^i.toNat • y = (f.map.f i).hom x

theorem divides_nonpos (f : A ⟶ B) {i : ℤ} (hi : i ≤ 0) (x : A.X.X i) : Divides μ f i x :=
  ⟨_, by rw [show i.toNat = 0 by omega, pow_zero, one_smul]⟩

theorem divides_zero (f : A ⟶ B) (i : ℤ) : Divides μ f i 0 :=
  ⟨0, by rw [smul_zero, map_zero]⟩

theorem membership (h : Regular μ B) (f : A ⟶ B) (i : ℤ) (x : A.X.X i) :
    x ∈ Preimage.term (f ≫ localize μ B h) (toLocalized h) i ↔ ∃ y : (U).X i, μ^i.toNat • first μ B.X i y =
      μ^(-i).toNat • (f.map.f i).hom x := by
  exact exists_congr (fun y => lift_iff h i y ((f.map.f i).hom x))

theorem divides (h : Regular μ B) (f : A ⟶ B) (i : ℤ) (x : Preimage.term (f ≫ localize μ B h) (toLocalized h) i) : Divides μ f i x.val := by
  by_cases hi : i ≤ 0
  · exact divides_nonpos f hi _
  obtain ⟨z,hz⟩ := (membership h f i _).mp x.property
  rw [show (-i).toNat = 0 by omega, pow_zero, one_smul] at hz
  exact ⟨_, hz⟩

theorem negative (h : Regular μ B) (f : A ⟶ B) {i : ℤ} (hi : i < 0) (x : A.X.X i) : x ∈ Preimage.term (f ≫ localize μ B h) (toLocalized h) i := by
  let y := (f.map.f i).hom x
  let m := (-i-1).toNat
  refine (membership h f i x).mpr ⟨⟨(μ^(m+1) • y, μ^m • (B.X.d i (i+1)).hom y), ?_, ?_⟩, ?_⟩
  · rw [map_smul, pow_succ', mul_smul]
  · rw [map_smul]
    have hz : (B.X.d (i+1) (i+1+1)).hom ((B.X.d i (i+1)).hom y) = 0 :=
      ConcreteCategory.congr_hom (B.X.d_comp_d _ _ _) y
    rw [hz, smul_zero]
  · rw [show i.toNat = 0 by omega, pow_zero, one_smul,
      show (-i).toNat = m+1 by dsimp only [m]; omega]
    rfl

theorem of_divides (h : Regular μ B) (f : A ⟶ B) {i : ℤ} {x : A.X.X i} (hx : Divides μ f i x)
    (hd : Divides μ f (i+1) ((A.X.d i (i+1)).hom x)) : x ∈ Preimage.term (f ≫ localize μ B h) (toLocalized h) i := by
  by_cases hi : i < 0
  · exact negative h f hi x
  obtain ⟨y,hy⟩ := hx
  obtain ⟨z,hz⟩ := hd
  have hdy : (B.X.d i (i+1)).hom y = μ • z := by
    apply (h (i+1)).pow i.toNat
    change μ^i.toNat • _ = μ^i.toNat • _
    rw [← map_smul, hy, ← mul_smul, ← pow_succ,
      show i.toNat + 1 = (i+1).toNat by omega, hz]
    exact ConcreteCategory.congr_hom (f.map.comm i (i+1)) x
  have hdz : (B.X.d (i+1) (i+1+1)).hom z = 0 := by
    apply h _
    change μ • _ = μ • (0 : B.X.X _)
    rw [← map_smul, ← hdy, smul_zero]
    exact ConcreteCategory.congr_hom (B.X.d_comp_d _ _ _) y
  refine (membership h f i x).mpr ⟨⟨(y,z),hdy,hdz⟩, ?_⟩
  rw [show (-i).toNat = 0 by omega, pow_zero, one_smul]
  exact hy

theorem mem_iff (h : Regular μ B) (f : A ⟶ B) {i : ℤ} {x : A.X.X i} :
    x ∈ Preimage.term (f ≫ localize μ B h) (toLocalized h) i ↔ Divides μ f i x ∧ Divides μ f (i+1) ((A.X.d i (i+1)).hom x) :=
  ⟨fun hx => ⟨divides h f i ⟨x,hx⟩,
    divides h f (i+1) ⟨_,Preimage.d_mem _ _ i (i+1) ⟨x,hx⟩⟩⟩,
    fun q => of_divides h f q.1 q.2⟩

end Integral

end Masullo.Complete.EInfinity.BEDecalage
