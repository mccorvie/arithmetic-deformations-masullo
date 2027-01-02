module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Factor

/-!
# Naturality of the integral lift for chain maps

Paper: Complete I.3.5.3.1, p. 102 and A.7.6.11, p. 595. Any commutative square of evaluations
lifts uniquely through décalage on the target side. This statement concerns strict diagrams of
complexes.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open CategoryTheory Masullo.ADI.Scholze
variable {R : Type} [CommRing R] {c : R}

variable {X K : CochainComplex (ModuleCat.{0} R) ℤ}

variable {X' K' : CochainComplex (ModuleCat.{0} R) ℤ}
  {g : X ⟶ etaObj c K} {f : X ⟶ K}

theorem Realizes.pre (h : Realizes c g f) (a : X' ⟶ X) :
    Realizes c (a ≫ g) (a ≫ f) :=
  fun i x => h i ((a.f i).hom x)

theorem Realizes.post (h : Realizes c g f) (b : K ⟶ K') :
    Realizes c (g ≫ (etaComplex c).map b) (f ≫ b) := by
  intro i x
  change c ^ i.toNat • (b.f i).hom ((first c K i).hom ((g.f i).hom x)) =
    (b.f i).hom ((f.f i).hom x)
  rw [← map_smul, h i x]

theorem square (hf : Data c f) {f' : X' ⟶ K'} (hf' : Data c f')
    (a : X ⟶ X') (b : K ⟶ K') (h : a ≫ f' = f ≫ b) :
    a ≫ hf'.lift = hf.lift ≫ (etaComplex c).map b := by
  have w := hf'.realizes.pre a
  rw [h] at w
  exact unique hf'.regular w (hf.realizes.post b)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
