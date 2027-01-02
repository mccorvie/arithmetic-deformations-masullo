module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_General
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Cone

/-!
# Derived reduction on the arrow, including its cone

The order of the two cones can be interchanged. Thus the almost
criterion can equivalently be tested on the cone of the reduced arrow.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed

attribute [local instance] HasDerivedCategory.standard

section

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (q : ℕ)
local notation "ρ" => (Masullo.ADIV.PrimeComparison.FiniteFixed.reduction (C := C) q)
local notation "D" => (derivedReduction (C := C) q)

/-- A third term of a triangle on multiplication by q is the usual
derived reduction. -/
def thirdReductionIso {Z B : DerivedCategory C} (s : Z ⟶ B) (t : B ⟶ Z⟦(1 : ℤ)⟧)
    (h : Triangle.mk (q • 𝟙 Z) s t ∈ distTriang _) :
    B ≅ (D).obj Z := by
  let K := Q.objPreimage Z
  let e := (Q.objObjPreimageIso Z).symm
  let u := isoTriangleOfIso₁₂ _ _ h (mappingCone_triangle_distinguished (q • 𝟙 K)) e e
    (by
      change (q • 𝟙 Z) ≫ e.hom = e.hom ≫ Q.map (q • 𝟙 K)
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp,
        Preadditive.comp_nsmul, Category.comp_id])
  exact Triangle.π₃.mapIso u ≪≫ ((derivedReductionIso q).app K).symm ≪≫
    (D).mapIso e.symm

private def exchange (K L : CochainComplex C ℤ) (f : K ⟶ L) :
    (D).obj (Q.obj (mappingCone f)) ≅ Q.obj (mappingCone ((ρ).map f)) := by
  have he : mappingCone.map f f (q • 𝟙 K) (q • 𝟙 L) (by simp) = q • 𝟙 (mappingCone f) := by
    ext i
    simp [mappingCone.ext_from_iff _ (i + 1) i rfl, mappingCone.map]
  refine ((derivedReductionIso q).app (mappingCone f)) ≪≫ Q.mapIso ?_
  change mappingCone (q • 𝟙 (mappingCone f)) ≅ _
  rw [← he]
  exact exchangeIso f f (q • 𝟙 K) (q • 𝟙 L) (by simp)

/-- Exchange reduction and the cone of an arbitrary derived arrow,
using a representative triangle and its cone exchange isomorphism. -/
theorem reducedConeIso (T : Triangle (DerivedCategory C)) (h : T ∈ distTriang _)
    {W : DerivedCategory C} (b : (D).obj T.obj₂ ⟶ W) (d : W ⟶ ((D).obj T.obj₁)⟦(1 : ℤ)⟧)
    (k : Triangle.mk ((D).map T.mor₁) b d ∈ distTriang _) :
    Nonempty ((D).obj T.obj₃ ≅ W) := by
  obtain ⟨r, l, f, ⟨e⟩⟩ := (DerivedCategory.mem_distTriang_iff T).mp h
  let x : (D).obj T.obj₁ ≅ Q.obj ((ρ).obj r) :=
    (D).mapIso (Triangle.π₁.mapIso e) ≪≫ (derivedReductionIso q).app r
  let y : (D).obj T.obj₂ ≅ Q.obj ((ρ).obj l) :=
    (D).mapIso (Triangle.π₂.mapIso e) ≪≫ (derivedReductionIso q).app l
  let u := isoTriangleOfIso₁₂ _ _ k (mappingCone_triangle_distinguished ((ρ).map f))
    x y (by
      have h₁ : T.mor₁ ≫ e.hom.hom₂ = e.hom.hom₁ ≫ Q.map f := e.hom.comm₁
      change (D).map T.mor₁ ≫ (D).map e.hom.hom₂ ≫ (derivedReductionIso q).hom.app l =
        ((D).map e.hom.hom₁ ≫ (derivedReductionIso q).hom.app r) ≫ Q.map ((ρ).map f)
      rw [← Functor.map_comp_assoc, h₁, Functor.map_comp, Category.assoc, Category.assoc]
      exact congrArg ((D).map e.hom.hom₁ ≫ ·) ((derivedReductionIso q).hom.naturality f))
  exact ⟨(D).mapIso (Triangle.π₃.mapIso e) ≪≫ exchange q r l f ≪≫ (Triangle.π₃.mapIso u).symm⟩

end

namespace Coefficient
universe v
variable {R : Type v} [CommRing R] (q : ℕ) (a : ℕ → R)

private theorem transport {X Y : DerivedCategory (ModuleCat.{v} R)} (e : X ≅ Y)
    (h : ∀ i n (x : (homologyFunctor (ModuleCat.{v} R) i).obj Y), a n • x = 0) :
    ∀ i n (x : (homologyFunctor (ModuleCat.{v} R) i).obj X), a n • x = 0 := by
  intro i n x
  apply (ModuleCat.mono_iff_injective ((homologyFunctor (ModuleCat.{v} R) i).mapIso e).hom).mp inferInstance
  rw [map_smul, map_zero]
  exact h i n _

/-- The same almost comparison can be tested on any cone of the reduced map. -/
theorem almost_iff_reduced {X Y W : DerivedCategory (ModuleCat.{v} R)} (f : X ⟶ Y)
    (b : (derivedReduction q).obj Y ⟶ W) (d : W ⟶ ((derivedReduction q).obj X)⟦(1 : ℤ)⟧)
    (k : Triangle.mk ((derivedReduction q).map f) b d ∈ distTriang _) :
    Almost q a f ↔ ∀ i n (x : (homologyFunctor (ModuleCat.{v} R) i).obj W), a n • x = 0 := by
  constructor
  · rintro ⟨Z,u,v,h,B,s,t,l,ha⟩
    obtain ⟨e⟩ := reducedConeIso q _ h b d k
    exact transport a ((thirdReductionIso q s t l ≪≫ e).symm) ha
  · intro ha
    obtain ⟨Z,u,v,h⟩ := distinguished_cocone_triangle f
    obtain ⟨B,s,t,l⟩ := distinguished_cocone_triangle (q • 𝟙 Z)
    obtain ⟨e⟩ := reducedConeIso q _ h b d k
    exact ⟨Z,u,v,h,B,s,t,l,transport a (thirdReductionIso q s t l ≪≫ e) ha⟩

/-- An isomorphism of the two reduced arrows transports the almost criterion. -/
theorem almost_of_square {X Y X' Y' : DerivedCategory (ModuleCat.{v} R)} (f : X ⟶ Y) (g : X' ⟶ Y')
    (e : (derivedReduction q).obj X ≅ (derivedReduction q).obj X') (j : (derivedReduction q).obj Y ≅ (derivedReduction q).obj Y')
    (h : (derivedReduction q).map f ≫ j.hom = e.hom ≫ (derivedReduction q).map g) (ha : Almost q a f) :
    Almost q a g := by
  obtain ⟨W,b,d,k⟩ := distinguished_cocone_triangle ((derivedReduction q).map f)
  obtain ⟨W',b',d',k'⟩ := distinguished_cocone_triangle ((derivedReduction q).map g)
  let i : W ≅ W' := Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ k k' e j h)
  exact (almost_iff_reduced q a g b' d' k').mpr
    (transport a i.symm ((almost_iff_reduced q a f b d k).mp ha))

/-- Precomposition by an arrow invertible modulo q preserves almost comparison. -/
theorem almost_pre {X Y Z : DerivedCategory (ModuleCat.{v} R)} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsIso ((derivedReduction q).map f)) (hg : Almost q a g) : Almost q a (f ≫ g) := by
  refine almost_of_square q a g _ (asIso ((derivedReduction q).map f)).symm (Iso.refl _) ?_ hg
  simp only [Functor.map_comp, Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv,
    IsIso.inv_hom_id_assoc]

/-- Postcomposition by an arrow invertible modulo q preserves almost comparison. -/
theorem almost_post {X Y Z : DerivedCategory (ModuleCat.{v} R)} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Almost q a f) (hg : IsIso ((derivedReduction q).map g)) : Almost q a (f ≫ g) := by
  refine almost_of_square q a f _ (Iso.refl _) (asIso ((derivedReduction q).map g)) ?_ hf
  simp only [Functor.map_comp, Iso.refl_hom, Category.id_comp, asIso_hom]

end Coefficient

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
