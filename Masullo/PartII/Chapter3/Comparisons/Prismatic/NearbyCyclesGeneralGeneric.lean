module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralSpecialLift

/-!
# The analytic comparison on the formal étale site
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite Filter

open AdicConstants

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
local notation "k" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation:max "Sp" A:arg => Functor.obj (models P) (op A)
local notation:max "sp" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)
variable {W D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    [TauCeti.IsCell p W] {X Y Z : PadicFormalTarget P}

variable {A B C L R S T E F G : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

open AlgebraicGeometry DerivedCategory

attribute [local instance] HasDerivedCategory.standard

theorem cell_factors (hs : SmoothPadic P X) {V : AsSmall.{u+1} (Over X)}
    (hv : ∀ n, Etale ((ULift.down V).hom.app n)) (w : Sp W ⟶ X) :
    Factors (inclusion X) (model w) V := by
  intro y
  obtain ⟨A, hA, j, x, hj, hx⟩ := cell_open hs w
  obtain ⟨B, f, z, t, hf, hz, ht, e⟩ := formal_lift (ULift.down V).hom hv j x y.down.left
    ((Over.w y.down).trans hx.symm)
  let U : AdicEt (eta X) := op (ULift.up ⟨_, hf.basis hA j hj⟩)
  have h : sp z ≫ sp f ≫ j = w := by rw [← sp_comp_assoc, hz, hx]
  exact ⟨U, ULift.up (Over.homMk t ht), ULift.up (Over.homMk (sp z) h),
    ULift.ext (Over.OverMorphism.ext e)⟩

/-- The analytic chart test holds at every formal étale model over a smooth target. -/
theorem etale_charts (hs : SmoothPadic P X) (V : AsSmall.{u+1} (Over X))
    (hv : ∀ n, Etale ((ULift.down V).hom.app n)) : Charts X V :=
  charts_of_factors hs hv fun _ _ w => cell_factors hs hv w

/-- Paper: Complete II.3.8.4.1, p. 211. The canonical generic comparison for
finite constant coefficients on the formal étale site, for the actual
analytic topology including valuation points of all ranks. -/
theorem constants_formal (o : P.obj.prism.Orientation) (hs : SmoothPadic P X) (m : ℕ)
    [NeZero m] : IsIso ((formalSheaf X).mapDerivedCategory.map (genericComparison X m)) := by
  apply formalSheaf_isIso_of_affine X o hs
  intro R x _ he
  exact (etale_charts hs (model x) he).comparison m

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
