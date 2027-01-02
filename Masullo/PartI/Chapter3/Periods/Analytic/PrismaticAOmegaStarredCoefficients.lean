module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredTotal

/-!
# The two coefficient identities for starred evaluation

Paper: Complete, I.1.7.1.1, p. 47, and I.3.5.3.1, p. 102.
Evaluate the full starred algebra before taking normalized coefficients.
The exterior sign and the totalization signs are imposed by the existing
complexes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open CategoryTheory TopRep PeriodChart Masullo.ADII Masullo.ADII.ToricPresentation
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "π" => ComplexShape.up ℕ
attribute [local instance] affineTensorSigns

variable {k G : Type} [CommRing k] [TopologicalSpace k] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {r : ℕ} (g : Fin r → G) (X : TopRep.{0} k G) (s : S →+* k)
  {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)

local notation "W" b:max => TopRep.V (resolutionX X (b+1))

local notation "A" b:max => (U.starred.obj ⦋b⦌)

/-- Formula on one exterior basis element. The second identity inserts
the weight for the index omitted on the right. -/
structure Coefficients where
  coeff (b a : ℕ) (I : Fin a ↪o Fin r) : A b →ₛₗ[s] W b
  face (b a : ℕ) (I : Fin a ↪o Fin r) (x : A b) :
    coeff (b+1) a I (cofaceSum U.starred b x) = (d X (b+1)).hom (coeff b a I x)
  star (b a : ℕ) (I : Fin (a+1) ↪o Fin r) (j : Fin (a+1)) (x : A b) :
    coeff b (a+1) I (U.starPartial b (I j) x) =
      generatorDiff g (resolutionX X (b+1)) (I j) (coeff b a (j.succAboveOrderEmb.trans I) x)

namespace Coefficients

variable {g X s U} (z : Coefficients g X s U)

/-- Restrict to normalized coefficients in each exterior component. -/
def value (b a : ℕ) : (U.column b).X a →ₛₗ[s] ((Fin a ↪o Fin r) → W b) where
  toFun x I := z.coeff b a I (x I).val
  map_add' _ _ := funext fun I => map_add (z.coeff b a I) _ _
  map_smul' c _ := funext fun I => LinearMap.map_smulₛₗ (z.coeff b a I) c _

theorem value_face (b a : ℕ) (x : (U.column b).X a) :
    z.value (b+1) a ((U.columnStep b).f a x) =
      fun I => (d X (b+1)).hom (z.value b a x I) := by
  funext I
  change z.coeff (b+1) a I (((U.columnStep b).f a x) I).val = _
  have he : ((U.columnStep b).f a x) I = normalizedStep U.starred b (x I) :=
    (U.exists_columnStep b).exists.choose_spec a x I
  rw [he]
  exact z.face b a I (x I).val

private theorem value_star' (b a : ℕ)
    (x : (Fin a ↪o Fin r) → normalizedCoeff U.starred b)
    (I : Fin (a+1) ↪o Fin r) :
    z.coeff b (a+1) I ((jacksonDifferential (U.normalizedPartial b) a x) I).val =
      differential (generatorDiff g (resolutionX X (b+1))) a (fun J => z.coeff b a J (x J).val) I := by
  simp only [jacksonDifferential, differential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he (y : normalizedCoeff U.starred b) :
      (U.normalizedPartial b (I j) y).val = U.starPartial b (I j) y.val :=
    (U.exists_normalizedPartial b (I j)).exists.choose_spec y
  rw [he, z.star b a I j]

theorem value_star (b a : ℕ) (x : (U.column b).X a) :
    z.value b (a+1) ((U.column b).d a (a+1) x) =
      differential (generatorDiff g (resolutionX X (b+1))) a (z.value b a x) := by
  funext I
  dsimp only [column, jacksonComplex, CochainComplex.of]
  rw [CochainComplex.of_d]
  exact z.value_star' b a x I

/-- A coefficient calculation on the full algebra defines the two
commuting differentials on normalized forms. -/
def evaluation : Evaluation g X s U where
  value := z.value
  face := z.value_face
  star := z.value_star

theorem evaluation_value (b a : ℕ) (x : (U.column b).X a) (I : Fin a ↪o Fin r) :
    z.evaluation.value b a x I = z.coeff b a I (x I).val := by rfl

end Coefficients
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
