module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Sectionwise

/-!
# Checking injectivity on locally constant sections

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Check the kernel on the image of constant presheaf elements.
A section over an object covered by the empty sieve is already zero.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {A : Type 1} [CommRing A]

local notation "M" => (ModuleCat A : Type 2)


variable [HasSheafify J (ModuleCat.{1} A)]
local notation "K" => constantSheaf J M


/-- The canonical section given by a coefficient. -/
@[expose] def constSection (J : GrothendieckTopology C) [HasSheafify J M]
    (X : M) (V : C) : X ⟶ ((constantSheaf J M).obj X).obj.obj (op V) :=
  (toSheafify J ((Functor.const Cᵒᵖ).obj X)).app (op V)

theorem module_separated (F : Sheaf J M) {V : C} {R : Sieve V} (hR : R ∈ J V)
    {x y : F.obj.obj (op V)} (h : ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
      F.obj.map g.op x = F.obj.map g.op y) : x = y := by
  have hF := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget M)).mp F.property
  exact ((isSheaf_iff_isSheaf_of_type _ _).mp hF).isSeparated R hR |>.ext h

theorem constant_injective [J.WEqualsLocallyBijective M] {X : M} {F : Sheaf J M}
    (a : (K).obj X ⟶ F)
    (ha : ∀ (V : C) (x : X), a.hom.app (op V) (constSection J X V x) = 0 →
      x = 0 ∨ (⊥ : Sieve V) ∈ J V)
    (U : C) : Function.Injective (a.hom.app (op U)) := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  let u := toSheafify J ((Functor.const Cᵒᵖ).obj X)
  have : Presheaf.IsLocallySurjective J u := Presheaf.isLocallySurjective_toSheafify' _ _
  refine module_separated ((K).obj X) (Presheaf.imageSieve_mem J u y) ?_
  rintro V g ⟨x,hx⟩
  change constSection J X V x = ((K).obj X).obj.map g.op y at hx
  have hn : a.hom.app (op V) (constSection J X V x) = 0 := by
    rw [hx]
    exact (ConcreteCategory.congr_hom (a.hom.naturality g.op) y).trans
      (by rw [ModuleCat.comp_apply, hy, map_zero])
  rcases ha V x hn with hx' | he
  · rw [← hx, hx', map_zero, map_zero]
  · exact module_separated _ he (fun _ _ h => h.elim)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
