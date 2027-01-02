module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Reduce
import StacksFrontier.CategoryTheory.Triangulated.ScalarNilpotence

/-!
# Detecting the almost comparison on complexes

The criterion is stated on derived arrows. For a represented arrow the
two literal mapping cones suffice. Uniform nilpotence for the fractional
scalars in each fixed degree suffices as well.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient

open CategoryTheory CategoryTheory.Limits Pretriangulated DerivedCategory CochainComplex

attribute [local instance] HasDerivedCategory.standard

section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (p : R)
  (a : ℕ → R)

private theorem fractional_dvd (h : ∀ n, ∃ b, a n = (p + b * a (n+1)) * a (n+1))
    (d : ℕ) (n : ℕ) :
    ∃ b c : R, a n = p * b + a (n+d) ^ (d+1) * c := by
  induction d generalizing n with
  | zero => exact ⟨0, 1, by simp⟩
  | succ d ih =>
    obtain ⟨r, hr⟩ := h n
    obtain ⟨b,c,hc⟩ := ih (n+1)
    let u := a (n+1+d)
    refine ⟨a (n+1) + r * b * (a (n+1) + u^(d+1) * c), r * u^d * c^2, ?_⟩
    rw [hr, show n + (d+1) = n+1+d by omega, hc]
    change (p + r * (p * b + u^(d+1) * c)) * (p * b + u^(d+1) * c) = _
    dsimp only [u]
    ring

private theorem remove_exponent (h : ∀ n, ∃ b, a n = (p + b * a (n+1)) * a (n+1))
    (hs : ∀ x : M, (p*p) • x = 0)
    (d : ℕ) (hd : ∀ n (x : M), a n ^ d • x = 0) (n : ℕ) (x : M) :
    a n • x = 0 := by
  have dv (m : ℕ) (y : M) : ∃ z, a m • y = p • z := by
    obtain ⟨b,c,hc⟩ := fractional_dvd p a h d m
    refine ⟨b • y, ?_⟩
    rw [hc, add_smul, mul_smul, pow_succ, mul_assoc, mul_smul, hd, add_zero]
  obtain ⟨b,hb⟩ := h n
  obtain ⟨y,hy⟩ := dv (n+1) x
  obtain ⟨z,hz⟩ := dv (n+1) y
  rw [hb, mul_smul, hy, add_smul, mul_smul, smul_comm (a (n+1)) p y, hz,
    ← mul_smul p p y, hs, ← mul_smul p p z, hs, smul_zero, add_zero]

end

universe v
variable {R : Type v} [CommRing R] (p : ℕ) (a : ℕ → R)

/-- Take the cone of the arrow and then the cone of multiplication by p. -/
@[expose] def reducedCone {X Y : CochainComplex (ModuleCat.{v} R) ℤ} (f : X ⟶ Y) :=
  mappingCone (p • 𝟙 (mappingCone f))

private theorem scalar_triangle (X : CochainComplex (ModuleCat.{v} R) ℤ) :
    ∃ (b : Q.obj X ⟶ Q.obj (mappingCone (p • 𝟙 X)))
      (d : Q.obj (mappingCone (p • 𝟙 X)) ⟶ (Q.obj X)⟦(1 : ℤ)⟧),
      Triangle.mk (p • 𝟙 (Q.obj X)) b d ∈ distTriang _ := by
  let T := Q.mapTriangle.obj (mappingCone.triangle (p • 𝟙 X))
  refine ⟨T.mor₂, T.mor₃, ?_⟩
  rw [← Q.map_id, ← Q.map_nsmul]
  exact mappingCone_triangle_distinguished _

private theorem killed_sq (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ)
    (x : (mappingCone (p • 𝟙 X)).homology i) : ((p : R) * p) • x = 0 := by
  obtain ⟨b,d,h⟩ := scalar_triangle p X
  rw [← Nat.cast_smul_eq_nsmul R p (𝟙 (Q.obj X))] at h
  have hz := Stacks.Triangulated.smul_id_obj₃_sq_eq_zero_of_mor₁_eq_smul_id (p : R) b d h
  let H := DerivedCategory.homologyFunctor (ModuleCat.{v} R) i
  rw [← Nat.cast_mul, Nat.cast_smul_eq_nsmul R] at hz
  have hl := congrArg H.map hz
  rw [Functor.map_nsmul, H.map_id, H.map_zero, ← Nat.cast_smul_eq_nsmul R (p*p) (𝟙 _),
    Nat.cast_mul] at hl
  let e := (homologyFunctorFactors (ModuleCat.{v} R) i).app (mappingCone (p • 𝟙 X))
  apply (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  rw [map_smul, map_zero]
  exact ConcreteCategory.congr_hom hl (e.inv x)

/-- Evaluate the almost criterion by taking the two chain cones on a representative. -/
theorem almost_map_iff {X Y : CochainComplex (ModuleCat.{v} R) ℤ} (f : X ⟶ Y) :
    Almost p a (Q.map f) ↔ ∀ i n (x : (reducedCone p f).homology i), a n • x = 0 := by
  let C := mappingCone f
  let T := Q.mapTriangle.obj (mappingCone.triangle f)
  have ht := mappingCone_triangle_distinguished f
  obtain ⟨u,w,hu⟩ := scalar_triangle p C
  let e (i : ℤ) := (homologyFunctorFactors (ModuleCat.{v} R) i).app (reducedCone p f)
  constructor
  · rintro ⟨Z,b,d,h,B,j,k,hb,hx⟩ i n x
    let l : Q.obj C ≅ Z := Triangle.π₃.mapIso
      (isoTriangleOfIso₁₂ _ _ ht h (Iso.refl _) (Iso.refl _)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    let m : Q.obj (reducedCone p f) ≅ B := Triangle.π₃.mapIso
      (isoTriangleOfIso₁₂ _ _ hu hb l l (by
        change (p • 𝟙 _) ≫ l.hom = l.hom ≫ (p • 𝟙 _)
        rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]))
    let s := (e i).symm ≪≫ (homologyFunctor _ i).mapIso m
    apply (ModuleCat.mono_iff_injective s.hom).mp inferInstance
    rw [map_smul, map_zero]
    exact hx i n _
  · intro h
    refine ⟨Q.obj C,T.mor₂,T.mor₃,ht,_,u,w,hu,?_⟩
    intro i n x
    apply (ModuleCat.mono_iff_injective (e i).hom).mp inferInstance
    exact ((e i).hom.hom.map_smul _ _).trans ((h i n _).trans (map_zero (e i).hom.hom).symm)

/-- For each cohomological degree, it is enough to bound the exponent
independently of the fractional character. -/
theorem almost_map_of_powers (h : ∀ n, ∃ b, a n = ((p : R) + b * a (n+1)) * a (n+1))
    {X Y : CochainComplex (ModuleCat.{v} R) ℤ} (f : X ⟶ Y)
    (hd : ∀ i, ∃ k : ℕ, ∀ n (x : (reducedCone p f).homology i), a n ^ k • x = 0) :
    Almost p a (Q.map f) := by
  rw [almost_map_iff]
  intro i
  obtain ⟨d,hi⟩ := hd i
  exact remove_exponent (p : R) a h (killed_sq p (mappingCone f) i) d hi

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient
