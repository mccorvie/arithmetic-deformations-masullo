module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodDividedAlgebra_Weights
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Factor

/-!
# Recognizing the integral arrow on cochains

Paper: Complete I.3.5.3.1, pp. 102–103. A nonnegative realization of the divided map factors through the strict inverse image. The source of the test need not carry any algebra structure.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory HomologicalComplex
open Masullo.ADI.Scholze Masullo.Foundations.PrismaticSite.AOmega

variable {R : CommRingCat.{0}} {A B T : BEAlgebra R} {μ : R}
  {X : CochainComplex (ModuleCat.{0} R) ℤ}

/-- The underlying complex satisfies the inverse image property. -/
theorem factor_cochains (f : A ⟶ T) (v : B ⟶ T)
    (h : ∀ i, Function.Injective (v.map.f i).hom) (a : X ⟶ A.X) (b : X ⟶ B.X)
    (w : b ≫ v.map = a ≫ f.map) :
    ∃ l : X ⟶ (Preimage.algebra f v).X, l ≫ (Preimage.fst f v).map = a ∧
      l ≫ (Preimage.snd f v h).map = b := by
  have hw (i : ℤ) (x : X.X i) : (a.f i).hom x ∈ Preimage.term f v i :=
    ⟨(b.f i).hom x, congrArg (fun k : X ⟶ T.X => (k.f i).hom x) w⟩
  let l : X ⟶ Preimage.complex f v :=
    { f := fun i => ModuleCat.ofHom ((a.f i).hom.codRestrict _ (hw i))
      comm' := by
        intro i j _
        refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
        exact ConcreteCategory.congr_hom (a.comm i j) x }
  refine ⟨l, HomologicalComplex.hom_ext _ _ (fun i => rfl), ?_⟩
  apply HomologicalComplex.hom_ext
  intro i
  refine ModuleCat.hom_ext (LinearMap.ext fun x => h i ?_)
  exact (Preimage.column_apply f v h i ((l.f i).hom x)).trans
    (congrArg (fun k : X ⟶ T.X => (k.f i).hom x) w.symm)

/-- Signed divisibility reduces to the usual nonnegative identity on a
complex with no negative terms. -/
theorem integral_factor (h : Regular μ B) (f : A ⟶ B)
    (neg : ∀ i : ℤ, i < 0 → Subsingleton (X.X i))
    (a : X ⟶ A.X) (u : X ⟶ etaObj μ B.X)
    (hu : IntegralLift.Realizes μ u (a ≫ f.map)) :
    ∃ l : X ⟶ (Integral.source h f).X,
      l ≫ (Integral.forget h f).map = a ∧ l ≫ (Integral.lift h f).map = u := by
  apply factor_cochains (f ≫ localize μ B h) (toLocalized h) (Integral.eta_injective h) a u
  apply HomologicalComplex.hom_ext
  intro i
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  apply (Integral.lift_iff h i ((u.f i).hom x) ((a ≫ f.map).f i x)).mpr
  change μ ^ i.toNat • (IntegralLift.first μ B.X i).hom ((u.f i).hom x) =
    μ ^ (-i).toNat • ((a ≫ f.map).f i).hom x
  rw [hu i x]
  by_cases hi : i < 0
  · have := neg i hi
    rw [Subsingleton.elim x 0, map_zero, smul_zero]
  · rw [show (-i).toNat = 0 by omega, pow_zero, one_smul]

end Masullo.Complete.EInfinity.BEDecalage.Residue
