module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Adams
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Twist
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Diagram

/-!
# Twisted continuous forms on the induced charts

Complete, Theorem II.3.8.3.1, pp. 211–212 (TeX 17346–17385), left side of (2:eq:p-ht-forms).

On the charts `U_p^(1)` with `U = Spec R` étale over `X` the sections of `Ω̂^j{-j}` are the modules
`twistedForms p (chartRings f) j` used in the affine Hodge–Tate comparison, with their restriction
maps.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.ADIV Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open Masullo.ADIV.PrimeComparison.Prismatic
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (j : ℕ)

local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)

/-- The forms on the affine étale charts of `X`, tensored with the power `-j` of the conormal line of
the prism `completedBP p N`. -/
@[expose] def adamsTwistedForms : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} C where
  obj U := ModuleCat.of C ((adamsForms p N f j).obj U ⊗[C]
    linePower (conormal (completedBP p N)) (-(j : ℤ)))
  map r := ModuleCat.ofHom (((adamsForms p N f j).map r).hom.rTensor
    (linePower (conormal (completedBP p N)) (-(j : ℤ))))
  map_id U := by
    apply ModuleCat.hom_ext
    rw [(adamsForms p N f j).map_id]
    exact LinearMap.rTensor_id _ _
  map_comp r s := by
    apply ModuleCat.hom_ext
    rw [(adamsForms p N f j).map_comp]
    exact LinearMap.rTensor_comp _ _ _

/-- These are the twisted forms of the affine Hodge–Tate comparison, for the algebras of the affine
étale charts of `X`. -/
theorem adamsTwistedForms_eq : adamsTwistedForms p N f j = twistedForms p (chartRings f) j := by
  rfl

theorem adamsTwistedForms_map {U V : X.AffineEtaleᵒᵖ} (r : U ⟶ V)
    (s : (adamsForms p N f j).obj U) (l : linePower (conormal (completedBP p N)) (-(j : ℤ))) :
    (adamsTwistedForms p N f j).map r (s ⊗ₜ[C] l) = (adamsForms p N f j).map r s ⊗ₜ[C] l := by rfl

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212, left side of (2:eq:p-ht-forms). The sections of
`Ω̂^j{-j}` on the induced chart `U_p^(1)`. -/
def adamsTwistedSections (U : X.AffineEtale) : (adamsTwistedForms p N f j).obj (op U) ≃ₗ[C]
    (twistedOmega (adamsOver p N f) j 0).obj.obj (op ((adamsCharts p N f).obj U)) :=
  TensorProduct.congr (adamsSections p N f j U)
    (linePowerCast (conormal (completedBP p N)) (zero_sub (j : ℤ)).symm)

theorem adamsTwistedSections_tmul (U : X.AffineEtale) (s : (adamsForms p N f j).obj (op U))
    (l : linePower (conormal (completedBP p N)) (-(j : ℤ))) :
    adamsTwistedSections p N f j U (s ⊗ₜ[C] l) = adamsSections p N f j U s ⊗ₜ[C]
      linePowerCast (conormal (completedBP p N)) (zero_sub (j : ℤ)).symm l := by rfl

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The restriction rule for `Ω̂^j{-j}` between
induced charts is that of `twistedForms`. -/
theorem adamsTwistedSections_map {U V : X.AffineEtale} (r : U ⟶ V)
    (z : (adamsTwistedForms p N f j).obj (op V)) :
    (twistedOmega (adamsOver p N f) j 0).obj.map ((adamsCharts p N f).map r).op
        (adamsTwistedSections p N f j V z) =
      adamsTwistedSections p N f j U ((adamsTwistedForms p N f j).map r.op z) := by
  have key : ((twistedOmega (adamsOver p N f) j 0).obj.map ((adamsCharts p N f).map r).op).hom.comp
        (adamsTwistedSections p N f j V).toLinearMap =
      (adamsTwistedSections p N f j U).toLinearMap.comp
        ((adamsTwistedForms p N f j).map r.op).hom := by
    apply TensorProduct.ext'
    intro s l
    exact congrArg (· ⊗ₜ[C] linePowerCast (conormal (completedBP p N)) (zero_sub (j : ℤ)).symm l)
      (adamsSections_map p N f j r s)
  exact LinearMap.congr_fun key z

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212, left side of (2:eq:p-ht-forms). The restriction
of `Ω̂^j{-j}` to the charts induced from `X` is the presheaf `twistedForms`. -/
def adamsTwistedFormsIso : adamsTwistedForms p N f j ⋙ ModuleCat.uliftFunctor.{u + 1} C ≅
    (adamsCharts p N f).op ⋙ (twistedOmega (adamsOver p N f) j 0).obj :=
  NatIso.ofComponents
    (fun U => (ULift.moduleEquiv.trans (adamsTwistedSections p N f j U.unop)).toModuleIso)
    (fun {U V} r => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact (adamsTwistedSections_map p N f j r.unop z.down).symm)

theorem adamsTwistedFormsIso_app (U : X.AffineEtale) (z : (adamsTwistedForms p N f j).obj (op U)) :
    (adamsTwistedFormsIso p N f j).hom.app (op U) (ULift.up z) =
      adamsTwistedSections p N f j U z := by rfl

end Masullo.Foundations.PrismaticSite.ContinuousForms
