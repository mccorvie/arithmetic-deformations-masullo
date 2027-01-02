module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ApproximateTorsion

/-!
# Passing finite approximation through reduction

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The exact sequence for division by p has a quotient given by p-torsion
in the following degree. The lifts here are needed only for finitely
many elements of that quotient.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory ModuleCat

universe u v w
variable {A : Type u} [CommRing A] (t : A) {X Y Z : ModuleCat.{v} A}


/-- A finite submodule inside an image lifts to a finite submodule. -/
theorem lift_finite (g : Z ⟶ Y) (P : Submodule A Y) (hP : P.FG)
    (h : ∀ y ∈ P, ∃ z : Z, g.hom z = y) :
    ∃ L : Submodule A Z, L.FG ∧ L.map g.hom = P := by
  induction P, hP using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨z,rfl⟩ := h x (Submodule.mem_span_singleton_self x)
    refine ⟨Submodule.span A {z},Submodule.fg_span_singleton _,?_⟩
    rw [Submodule.map_span,Set.image_singleton]
  | sup P Q _ _ iP iQ =>
    obtain ⟨L,hL,eL⟩ := iP fun y hy => h y (Submodule.mem_sup_left hy)
    obtain ⟨M,hM,eM⟩ := iQ fun y hy => h y (Submodule.mem_sup_right hy)
    exact ⟨L ⊔ M,hL.sup hM,by rw [Submodule.map_sup,eL,eM]⟩

/-- Exactness at Z, and identification of the image in Y with the subgroup
annihilated by p, imply the required uniform estimate on Z. -/
theorem finiteApproximation_reduction (p : A) (f : X ⟶ Z) (g : Z ⟶ Y)
    (hex : ∀ z : Z, g.hom z = 0 → ∃ x : X, f.hom x = z)
    (hker : ∀ y : Y, p • y = 0 ↔ ∃ z : Z, g.hom z = y)
    (hX : finiteApproximation t X) (hY : torsionApproximation t p Y) :
    finiteApproximation t Z := by
  obtain ⟨Q,hQ,m,hm⟩ := hX
  obtain ⟨P,hP,hT,n,hn⟩ := hY
  obtain ⟨L,hL,e⟩ := lift_finite g P hP fun y hy => (hker y).mp (hT hy)
  refine ⟨L ⊔ Q.map f.hom,hL.sup (hQ.map _),m+n,fun z => ?_⟩
  have hz := hn (g.hom z) ((hker _).mpr ⟨z,rfl⟩)
  rw [← e] at hz
  obtain ⟨w,hw,ew⟩ := hz
  obtain ⟨x,hx⟩ := hex (t ^ n • z - w) (by rw [map_sub,map_smul,ew,sub_self])
  rw [pow_add,mul_smul]
  apply Submodule.mem_sup.mpr
  refine ⟨t ^ m • w,L.smul_mem _ hw, f.hom (t ^ m • x),⟨_,hm x,rfl⟩,?_⟩
  rw [map_smul,hx,← smul_add,add_sub_cancel]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
