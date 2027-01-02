module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PowerFactor

/-!
# Finite approximation of the group and of its p-torsion

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A uniform power acting through a finite module controls the corresponding
torsion subgroup if the finite module has finitely generated torsion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory ModuleCat

universe u v w
variable {A : Type u} [CommRing A] (t : A) {X Y Z : ModuleCat.{v} A}


/-- The two finiteness conditions before passage to the residue group. -/
@[expose] def finitePair (p : A) (X : ModuleCat.{v} A) : Prop :=
  Module.Finite A X ∧ (Submodule.torsionBy A X p).FG

/-- A power factorization gives a finitely generated submodule with bounded
quotient. -/
theorem finiteApproximation_of_factor (h : powerFactor t Y X) (hf : Module.Finite A X) :
    finiteApproximation t Y := by
  obtain ⟨n,f,g,e⟩ := h
  refine ⟨Submodule.map g.hom ⊤,Submodule.FG.map _ hf.fg_top,n,fun y => ?_⟩
  refine ⟨f.hom y,Submodule.mem_top,?_⟩
  change (f ≫ g).hom y = _
  rw [e,ModuleCat.hom_smul,LinearMap.smul_apply]
  rfl

/-- Finite approximation inside the subgroup killed by a given scalar. -/
@[expose] def torsionApproximation (p : A) (Y : ModuleCat.{v} A) : Prop :=
  ∃ P : Submodule A Y, P.FG ∧ P ≤ Submodule.torsionBy A Y p ∧
    ∃ n : ℕ, ∀ y : Y, p • y = 0 → t ^ n • y ∈ P

/-- Restricting both maps to p-torsion gives the second uniform bound. -/
theorem torsionApproximation_of_factor (p : A) (h : powerFactor t Y X)
    (hf : (Submodule.torsionBy A X p).FG) : torsionApproximation t p Y := by
  obtain ⟨n,f,g,e⟩ := h
  refine ⟨Submodule.map g.hom _,Submodule.FG.map g.hom hf,?_,n,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    change p • x = 0 at hx
    change p • g.hom x = 0
    rw [← map_smul,hx,map_zero]
  · intro y hy
    refine ⟨f.hom y,?_,?_⟩
    · change p • f.hom y = 0
      rw [← map_smul,hy,map_zero]
    · change (f ≫ g).hom y = _
      rw [e,ModuleCat.hom_smul,LinearMap.smul_apply]
      rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
