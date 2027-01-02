module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Cone

/-!
# Cancelling an almost comparison modulo p

Paper: Complete I.3.5.3.1, pp. 102–103. Use the octahedron for the three reduced maps. The two outer vanishing statements give a square of each fractional character on the middle group. The recursion on the characters removes that square.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed

attribute [local instance] HasDerivedCategory.standard

universe v
variable {R : Type v} [CommRing R] (p : ℕ) (a : ℕ → R)
local notation "H" i:max => DerivedCategory.homologyFunctor (ModuleCat R) i
local notation "D" => derivedReduction (C := ModuleCat R) p


private theorem square_first {U V W : DerivedCategory (ModuleCat.{v} R)}
    {u : U ⟶ V} {v : V ⟶ W} {w : W ⟶ U⟦(1 : ℤ)⟧}
    (ht : Triangle.mk u v w ∈ distTriang _)
    (hv : ∀ i n (x : (H i).obj V), a n • x = 0)
    (hw : ∀ i n (x : (H i).obj W), a n • x = 0)
    (i : ℤ) (n : ℕ) (x : (H i).obj U) : a n ^ 2 • x = 0 := by
  let T := Triangle.mk u v w
  let d := HomologySequence.δ T (i-1) i
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (HomologySequence.exact₁ T ht (i-1) i) (a n • x)
      ((map_smul ((H i).map u).hom _ x).trans (hv i n _))
  change d y = a n • x at hy
  rw [pow_two, mul_smul, ← hy, ← map_smul, hw, map_zero]

theorem almost_cancel {X Y : CochainComplex (ModuleCat.{v} R) ℤ}
    {Z : DerivedCategory (ModuleCat.{v} R)} (f : X ⟶ Y) (g : Q.obj Y ⟶ Z)
    (h : ∀ n, ∃ b, a n = ((p : R) + b * a (n+1)) * a (n+1))
    (hg : Almost p a g) (hfg : Almost p a (Q.map f ≫ g)) :
    Almost p a (Q.map f) := by
  obtain ⟨A, b₁, d₁, h₁⟩ := distinguished_cocone_triangle ((D).map (Q.map f))
  obtain ⟨B, b₂, d₂, h₂⟩ := distinguished_cocone_triangle ((D).map g)
  obtain ⟨C, b₃, d₃, h₃⟩ := distinguished_cocone_triangle ((D).map (Q.map f ≫ g))
  let o := Triangulated.someOctahedron ((D).map_comp (Q.map f) g).symm h₁ h₂ h₃
  have hs : Almost p (fun n => a n ^ 2) (Q.map f) :=
    (almost_iff_reduced p _ _ b₁ d₁ h₁).mpr
      (square_first a o.mem ((almost_iff_reduced p a _ b₃ d₃ h₃).mp hfg)
        ((almost_iff_reduced p a _ b₂ d₂ h₂).mp hg))
  exact almost_map_of_powers p a h f fun i =>
    ⟨2, (almost_map_iff p _ f).mp hs i⟩


end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient
