module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodDividedAlgebra_Divisibility
import StacksFrontier.Algebra.Homology.AbelianGroupComplexResolutions

/-!
# An exactness criterion for the source projection

Paper: Complete I.3.5.3.1, pp. 102–103. At each positive degree i one may adjust a cochain by a boundary when its differential is divisible by the next power. This gives both directions on cohomology, without any flatness assumption on the source.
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

/-- The reduction of the image modulo the degree's power has no obstruction
to the indicated boundary correction. -/
@[expose] def Correction (μ : R) (f : A ⟶ B) : Prop :=
  ∀ (n : ℤ), 0 < n+1 → ∀ x : A.X.X (n+1),
    Divides μ f (n+1+1) ((A.X.d (n+1) (n+1+1)).hom x) →
      ∃ y : A.X.X n, Divides μ f (n+1) (x - (A.X.d n (n+1)).hom y)

theorem correct (h : Regular μ B) (f : A ⟶ B) (hc : Correction μ f) (n : ℤ) (x : A.X.X (n+1))
    (h₁ : Divides μ f (n+1+1) ((A.X.d (n+1) (n+1+1)).hom x)) :
    ∃ z : Preimage.term (f ≫ localize μ B h) (toLocalized h) (n+1), ∃ y : A.X.X n, x = z.val + (A.X.d n (n+1)).hom y := by
  by_cases hn : 0 < n+1
  · obtain ⟨y,hy⟩ := hc n hn x h₁
    refine ⟨⟨_,of_divides h f hy ?_⟩, y, (sub_add_cancel _ _).symm⟩
    have he : (A.X.d (n+1) (n+1+1)).hom ((A.X.d n (n+1)).hom y) = 0 :=
      ConcreteCategory.congr_hom (A.X.d_comp_d _ _ _) y
    rw [map_sub, he, sub_zero]
    exact h₁
  · exact ⟨⟨x,of_divides h f (divides_nonpos f (by omega) x) h₁⟩, 0,
      (by rw [map_zero, add_zero])⟩

theorem lift_boundary (h : Regular μ B) (f : A ⟶ B) (hc : Correction μ f) (n : ℤ) (x : Preimage.term (f ≫ localize μ B h) (toLocalized h) (n+1)) (y : A.X.X n)
    (he : x.val = (A.X.d n (n+1)).hom y) :
    ∃ z : Preimage.term (f ≫ localize μ B h) (toLocalized h) n, (A.X.d n (n+1)).hom z.val = x.val := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  obtain ⟨z,w,hw⟩ := correct h f hc m y (he ▸ divides h f (m+1+1) x)
  refine ⟨z, ?_⟩
  have h₀ : (A.X.d (m+1) (m+1+1)).hom ((A.X.d m (m+1)).hom w) = 0 :=
    ConcreteCategory.congr_hom (A.X.d_comp_d _ _ _) w
  rw [he, hw, map_add, h₀, add_zero]

theorem forget_quasiIso (h : Regular μ B) (f : A ⟶ B) (hc : Correction μ f) : QuasiIso (forget h f).map := by
  apply (quasiIso_map_iff_of_preservesHomology _ (forget₂ (ModuleCat R) AddCommGrpCat)).mp
  refine ⟨fun i => ?_⟩
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
  apply HomologicalComplex₂.quasiIsoAt_of_elements _ n
  · intro y hy
    change (A.X.d (n+1) (n+1+1)).hom y = 0 at hy
    obtain ⟨z,w,hw⟩ := correct h f hc n y (by rw [hy]; exact divides_zero f _)
    refine ⟨z, ?_, w, hw⟩
    apply Subtype.ext
    have h₀ : (A.X.d (n+1) (n+1+1)).hom ((A.X.d n (n+1)).hom w) = 0 :=
      ConcreteCategory.congr_hom (A.X.d_comp_d _ _ _) w
    rw [hw, map_add, h₀, add_zero] at hy
    exact hy
  · intro x _ y hy
    obtain ⟨z,hz⟩ := lift_boundary h f hc n x y hy
    exact ⟨z,Subtype.ext hz⟩

end Integral

end Masullo.Complete.EInfinity.BEDecalage
