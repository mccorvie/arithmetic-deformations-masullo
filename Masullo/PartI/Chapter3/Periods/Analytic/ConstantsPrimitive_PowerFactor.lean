module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FixedComparison

/-!
# Factoring a scalar multiple of the identity through an integral object

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
This records the degreewise estimates for décalage. The exponent can
depend on the degree, and is retained under additive scalar-linear functors.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory ModuleCat

universe u v w
variable {A : Type u} [CommRing A] (t : A) {X Y Z : ModuleCat.{v} A}


section Factor

variable {C : Type w} [Category.{v} C] [Preadditive C] [Linear A C]
    {U V U' V' : C}

/-- A pair of maps whose composite acts as a power of the parameter. -/
@[expose] def powerFactor (U V : C) : Prop :=
  ∃ n : ℕ, ∃ f : U ⟶ V, ∃ g : V ⟶ U, f ≫ g = t ^ n • 𝟙 U

/-- Transport a factorization through two comparison isomorphisms. -/
theorem powerFactor_iso (a : U' ≅ U) (b : V ≅ V') (h : powerFactor t U V) :
    powerFactor t U' V' := by
  obtain ⟨n,f,g,e⟩ := h
  refine ⟨n,a.hom ≫ f ≫ b.hom,b.inv ≫ g ≫ a.inv,?_⟩
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc f, e, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Iso.hom_inv_id]

/-- A linear functor preserves the same exponent. -/
theorem powerFactor_map {D : Type*} [Category D] [Preadditive D] [Linear A D]
    (F : C ⥤ D) [F.Linear A] (h : powerFactor t U V) :
    powerFactor t (F.obj U) (F.obj V) := by
  obtain ⟨n,f,g,e⟩ := h
  exact ⟨n,F.map f,F.map g,by rw [← F.map_comp,e,F.map_smul,F.map_id]⟩

/-- The source of the map into V can be replaced by any isomorphic object. -/
theorem powerFactor_from (n : ℕ) (a : U' ⟶ U) [IsIso a] (f : U' ⟶ V)
    (g : V ⟶ U) (h : f ≫ g = t ^ n • a) : powerFactor t U V :=
  ⟨n,inv a ≫ f,g,by rw [Category.assoc,h,Linear.comp_smul,IsIso.inv_hom_id]⟩

end Factor

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
