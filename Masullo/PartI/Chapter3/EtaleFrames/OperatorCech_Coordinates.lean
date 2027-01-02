module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCech_Edge

/-!
# Computing the comparison at every coordinate

Paper: Complete I.3.5.3.1, pp. 102–103. Specialize the single edge and project to one intersection. This gives the original comparison with the prescribed projection.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite
open scoped Simplicial

namespace Tuple

open Masullo.ADII.Higher
variable {R : CommRingCat.{0}} {D E F : Atlas × SimplexCategory}
variable {A B C : Factor ⥤ ChainAlgebra R}

open Masullo.Complete.EInfinity OperatorSingleton AlgebraRoof AlgebraRoof.Family
open SSet SSet.HomotopyCategory
open scoped Simplicial
variable (l : C ⟶ A) (r : C ⟶ B)

private theorem cast_projection {K : Type*} [Category* K] {a b c d x y : K}
    (h : x = a) (k : y = b) {f : a ⟶ b} {p : b ⟶ d} {q : a ⟶ c} {g : c ⟶ d}
    (e : f ≫ p = q ≫ g) :
    (eqToHom h ≫ f ≫ eqToHom k.symm) ≫ eqToHom k ≫ p = eqToHom h ≫ q ≫ g := by
  subst x y
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, e]

theorem at_label (h : ∀ X, QuasiIso ((ChainAlgebra.evaluation R).map (l.app X)))
    (D : Atlas × SimplexCategory) (x : Label D) :
    homMk ((edge l r h).map
      (evalAt (K := nerve (Atlas × SimplexCategory)) (nerveEquiv.symm D)
        (TotalLoc.derivedAlgebras R).obj)) ≫
      eqToHom (at_point (terms B) D) ≫ (realize R).map (project B D x) =
    eqToHom (at_point (terms A) D) ≫ (realize R).map (project A D x) ≫
      span (l.app ⟨D, x⟩) (r.app ⟨D, x⟩) (h ⟨D, x⟩) := by
  rw [edge, AlgebraRoof.Family.at_comparison]
  exact cast_projection (at_point (terms A) D) (at_point (terms B) D) (span_project l r h D x)

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
