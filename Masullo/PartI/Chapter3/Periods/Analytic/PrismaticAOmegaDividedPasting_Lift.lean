module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Positive
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Naturality

/-!
# Strict pasting after degreewise division

Paper: Complete I.3.5.3.1, pp. 102–103. Equality of strict maps into a regular complex determines equality of their lifts to décalage, including after precomposition and postcomposition.
-/

public section
noncomputable section


namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
open CategoryTheory Masullo.ADI.Scholze HomologicalComplex
variable {R : Type} [CommRing R] {c : R}
variable {M N P K : CochainComplex (ModuleCat.{0} R) ℕ}

local notation "e" => ComplexShape.embeddingUpNat
local notation "E" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R)

theorem Realizes.preNat {a : M ⟶ K} {g : M.extend e ⟶ etaObj c (K.extend e)}
    (h : Realizes c g (extendMap a e)) (u : N ⟶ M) :
    Realizes c ((E).map u ≫ g) (extendMap (u ≫ a) e) := by
  have hh := h.pre ((E).map u)
  rw [show extendMap (u ≫ a) e = (E).map u ≫ extendMap a e from (E).map_comp u a]
  exact hh

theorem Realizes.postNat {a : M ⟶ K} {g : M.extend e ⟶ etaObj c (K.extend e)}
    (h : Realizes c g (extendMap a e)) (u : K ⟶ N) :
    Realizes c (g ≫ (etaComplex c).map ((E).map u)) (extendMap (a ≫ u) e) := by
  rw [show extendMap (a ≫ u) e = extendMap a e ≫ (E).map u from (E).map_comp a u]
  exact h.post _

theorem Realizes.paste {a : M ⟶ K} {b : N ⟶ K}
    {g : M.extend e ⟶ etaObj c (K.extend e)} {h : N.extend e ⟶ etaObj c (K.extend e)}
    (ha : Realizes c g (extendMap a e)) (hb : Realizes c h (extendMap b e))
    (hr : ∀ i, IsSMulRegular (K.X i) c)
    (u : P ⟶ M) (v : P ⟶ N) (he : u ≫ a = v ≫ b) :
    (E).map u ≫ g = (E).map v ≫ h := by
  have hw := ha.preNat u
  rw [he] at hw
  exact unique (extend_regular hr) hw (hb.preNat v)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
