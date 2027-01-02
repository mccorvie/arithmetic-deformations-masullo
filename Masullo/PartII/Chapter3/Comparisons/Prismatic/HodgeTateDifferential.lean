module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateDifferential_Functions
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Comparison

/-!
# The Bockstein of the Hodge–Tate complex is the differential of continuous forms

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17369–17384).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Construction 4.9 and Theorem 6.3.

Let `Y` be the Adams pullback of a smooth scheme over `A/I` and `L_J = J/J²`. The differential of
continuous forms gives a map of sheaves `Ω̂ʲ ⊗ L_J^(-j) ⟶ (Ω̂ʲ⁺¹ ⊗ L_J^(-j-1)) ⊗ L_J`, where the last
two factors contract to `L_J^(-j)`. Under the Hodge–Tate isomorphisms it is the Bockstein
`Hʲ(K̄) ⟶ Hʲ⁺¹(K̄) ⊗ L_J` of the conormal triangle, on the full formal étale site and with no sign.

The equation is checked on induced charts for all sections and extended by density of these charts.
No statement about products of cohomology sheaves is made or used.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateChart
open scoped TensorProduct

universe u
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G)

local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "Λ" n:arg => linePower (conormal (completedBP p N)) n

section Lines

/-- The comparisons of equal powers are inverse to each other. -/
theorem linePowerCast_cancel {R : Type u} [CommRing R] (M : ModuleCat.{u} R) {m n : ℤ}
    (h : m = n) (x : linePower M m) : linePowerCast M h.symm (linePowerCast M h x) = x := by
  subst h
  exact (LinearEquiv.congr_fun (linePowerCast_refl M m) _).trans
    (LinearEquiv.congr_fun (linePowerCast_refl M m) x)

/-- `lineRaise` for the conormal line of the completed prism. -/
@[expose] def adamsRaise (j : ℕ) : Λ (-(j : ℤ)) ≃ₗ[C] Λ (-((j + 1 : ℕ) : ℤ)) := lineRaise N p j

/-- `lineContract` for the conormal line of the completed prism. -/
@[expose] def adamsContract (j : ℕ) :
    Λ (-((j + 1 : ℕ) : ℤ)) →ₗ[C] (adamsConormal p N).L →ₗ[C] Λ (-(j : ℤ)) := lineContract N p j

theorem adamsContract_raise (j : ℕ) (ν : Λ (-(j : ℤ))) :
    adamsContract p N j (adamsRaise p N j ν) (adamsGenerator p N) = ν :=
  lineContract_raise N p j ν

theorem adamsRaise_contract (j : ℕ) (μ : Λ (-((j + 1 : ℕ) : ℤ))) (l : (adamsConormal p N).L) :
    adamsRaise p N j (adamsContract p N j μ l) ⊗ₜ[C] adamsGenerator p N = μ ⊗ₜ[C] l :=
  lineRaise_contract N p j μ l

/-- Add the dual of the class of `d_p` to the twist of `twistedOmega`. -/
@[expose] def twistRaise (j : ℕ) : Λ (0 - (j : ℤ)) ≃ₗ[C] Λ (0 - ((j + 1 : ℕ) : ℤ)) :=
  (linePowerCast _ (zero_sub (j : ℤ))).trans ((adamsRaise p N j).trans
    (linePowerCast _ (zero_sub ((j + 1 : ℕ) : ℤ)).symm))

theorem twistRaise_cast (j : ℕ) (ν : Λ (-(j : ℤ))) :
    twistRaise p N j (linePowerCast _ (zero_sub (j : ℤ)).symm ν) =
      linePowerCast _ (zero_sub ((j + 1 : ℕ) : ℤ)).symm (adamsRaise p N j ν) :=
  congrArg (fun κ => linePowerCast _ (zero_sub ((j + 1 : ℕ) : ℤ)).symm (adamsRaise p N j κ))
    (linePowerCast_cancel _ (zero_sub (j : ℤ)).symm ν)

/-- Contract the first dual factor of the twist of `twistedOmega` with the conormal line. No
generator enters its values on pure tensors, by `lineContract_dualTensor`. -/
@[expose] def twistContract (j : ℕ) :
    Λ (0 - ((j + 1 : ℕ) : ℤ)) →ₗ[C] (adamsConormal p N).L →ₗ[C] Λ (0 - (j : ℤ)) :=
  ((adamsContract p N j).comp (linePowerCast _ (zero_sub ((j + 1 : ℕ) : ℤ))).toLinearMap).compr₂
    (linePowerCast _ (zero_sub (j : ℤ)).symm).toLinearMap

theorem twistContract_apply (j : ℕ) (μ : Λ (0 - ((j + 1 : ℕ) : ℤ))) (l : (adamsConormal p N).L) :
    twistContract p N j μ l = linePowerCast _ (zero_sub (j : ℤ)).symm
      (adamsContract p N j (linePowerCast _ (zero_sub ((j + 1 : ℕ) : ℤ)) μ) l) := by rfl

/-- Contraction with the class of `d_p` removes the factor added by `twistRaise`. -/
theorem twistContract_raise (j : ℕ) (ν : Λ (0 - (j : ℤ))) :
    twistContract p N j (twistRaise p N j ν) (adamsGenerator p N) = ν := by
  obtain ⟨κ, rfl⟩ := (linePowerCast (conormal (completedBP p N)) (zero_sub (j : ℤ)).symm).surjective ν
  rw [twistRaise_cast, twistContract_apply,
    linePowerCast_cancel _ (zero_sub ((j + 1 : ℕ) : ℤ)).symm, adamsContract_raise]

theorem twistRaise_contract (j : ℕ) (μ : Λ (0 - ((j + 1 : ℕ) : ℤ))) (l : (adamsConormal p N).L) :
    twistRaise p N j (twistContract p N j μ l) ⊗ₜ[C] adamsGenerator p N = μ ⊗ₜ[C] l := by
  obtain ⟨κ, rfl⟩ := (linePowerCast (conormal (completedBP p N))
    (zero_sub ((j + 1 : ℕ) : ℤ)).symm).surjective μ
  rw [twistContract_apply, linePowerCast_cancel _ (zero_sub ((j + 1 : ℕ) : ℤ)).symm,
    twistRaise_cast]
  exact congrArg (TensorProduct.map (linePowerCast (conormal (completedBP p N))
    (zero_sub ((j + 1 : ℕ) : ℤ)).symm).toLinearMap LinearMap.id) (adamsRaise_contract p N j κ l)

end Lines

section Differential

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (j : ℕ)

local notation "Y" => adamsOver p N f

/-- The differential of twisted forms on a chart, `ω ⊗ ν ↦ (dω ⊗ [d_p]^∨ ν) ⊗ [d_p]`. -/
@[expose] def twistedDifferentialApp (V : (FormalEt Y)ᵒᵖ) :
    (twistedOmega Y j 0).obj.obj V →ₗ[C]
      (twistedOmega Y (j + 1) 0).obj.obj V ⊗[C] (adamsConormal p N).L :=
  ((TensorProduct.mk C ((twistedOmega Y (j + 1) 0).obj.obj V) (adamsConormal p N).L).flip
    (adamsGenerator p N)).comp
      (TensorProduct.map ((omegaD j Y).hom.app V).hom (twistRaise p N j).toLinearMap)

theorem twistedDifferentialApp_tmul (V : (FormalEt Y)ᵒᵖ) (s : (omegaHat Y j).obj.obj V)
    (ν : Λ (0 - (j : ℤ))) :
    twistedDifferentialApp p N f j V (s ⊗ₜ[C] ν) =
      ((omegaD j Y).hom.app V s ⊗ₜ[C] twistRaise p N j ν) ⊗ₜ[C] adamsGenerator p N := by rfl

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The differential of continuous forms with its
conormal twists, `Ω̂ʲ ⊗ L_J^(-j) ⟶ (Ω̂ʲ⁺¹ ⊗ L_J^(-j-1)) ⊗ L_J`, as a map of sheaves on the formal
étale site of the Adams pullback. Its definition uses only the differential `omegaD` and the
conormal line. By `twistedDifferential_contract` it does not depend on the generator `d_p`. -/
@[expose] def twistedDifferential : twistedOmega Y j 0 ⟶
    (sheafCompose (JEt Y) (tensorFunctor (adamsConormal p N).L)).obj (twistedOmega Y (j + 1) 0) :=
  ⟨{ app V := ModuleCat.ofHom (twistedDifferentialApp p N f j V)
     naturality V W r := by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro s ν
      exact congrArg (fun t : (omegaHat Y (j + 1)).obj.obj W =>
        (t ⊗ₜ[C] twistRaise p N j ν) ⊗ₜ[C] adamsGenerator p N)
          (ConcreteCategory.congr_hom ((omegaD j Y).hom.naturality r) s) }⟩

theorem twistedDifferential_app (V : (FormalEt Y)ᵒᵖ) (x : (twistedOmega Y j 0).obj.obj V) :
    (twistedDifferential p N f j).hom.app V x = twistedDifferentialApp p N f j V x := by rfl

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The twisted differential without reference to a
generator: a twist which is the contraction of `μ ∈ L_J^(-j-1)` with `l ∈ L_J` is replaced by
`μ ⊗ l`. Every twist is of this form. -/
theorem twistedDifferential_contract (V : (FormalEt Y)ᵒᵖ) (s : (omegaHat Y j).obj.obj V)
    (μ : Λ (0 - ((j + 1 : ℕ) : ℤ))) (l : (adamsConormal p N).L) :
    (twistedDifferential p N f j).hom.app V (s ⊗ₜ[C] twistContract p N j μ l) =
      (((omegaD j Y).hom.app V s ⊗ₜ[C] μ) ⊗ₜ[C] l :
        (twistedOmega Y (j + 1) 0).obj.obj V ⊗[C] (adamsConormal p N).L) :=
  congrArg (TensorProduct.map (TensorProduct.mk C ((omegaHat Y (j + 1)).obj.obj V)
    (Λ (0 - ((j + 1 : ℕ) : ℤ))) ((omegaD j Y).hom.app V s)) LinearMap.id)
      (twistRaise_contract p N j μ l)

end Differential

section Charts

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (j : ℕ)

local notation "Y" => adamsOver p N f
local notation "Z" => adamsCharts p N f

/-- The Hodge–Tate isomorphism on the sections over an induced chart. -/
theorem adamsHodgeTateIso_section
    (M : (U : X.AffineEtaleᵒᵖ) → Presentation N p ((chartRings f).obj U)) (U : X.AffineEtale)
    (z : (adamsTwistedForms p N f j).obj (op U)) :
    (adamsHodgeTateIso p N f j).hom.hom.app (op ((Z).obj U)) (adamsTwistedSections p N f j U z) =
      (adamsToCohomologySheaf p N f j).app (op ((Z).obj U))
        ((chartClasses p N f (U := U) (M (op U)) j).inv
          (ULift.up (((M (op U)).iso j).hom z))) :=
  (congrArg ((adamsHodgeTateIso p N f j).hom.hom.app (op ((Z).obj U)))
    (adamsTwistedFormsIso_app p N f j U z).symm).trans
      (ConcreteCategory.congr_hom (adamsHodgeTateIso_formula p N f j M (op U)) (ULift.up z))

/-- The Bockstein on derived sections of the class given by a class of cochains. -/
theorem adamsSectionBockstein_class {U : X.AffineEtale} (M : Presentation N p (chartRing f U))
    (c : M.classes j) :
    (adamsSectionBockstein p N f j).app (op ((Z).obj U))
        ((chartClasses p N f M j).inv (ULift.up c)) =
      (adamsConormal p N).twistTerm (adamsGenerator p N) _
        ((chartClasses p N f M (j + 1)).inv (ULift.up (classBockstein M j c))) := by
  let t := (adamsConormal p N).twist
  let E (n : ℕ) := chartClasses p N f M n
  have h := chartClasses_bockstein p N f M j ((E j).inv (ULift.up c))
  have hc : (E j).hom ((E j).inv (ULift.up c)) = ULift.up c :=
    ConcreteCategory.congr_hom (E j).inv_hom_id _
  refine (ConcreteCategory.congr_hom (t.mapIso (E (j + 1))).hom_inv_id _).symm.trans ?_
  have h' := congrArg (fun y : (ModuleCat.uliftFunctor.{u + 1, u} C).obj (M.classes j) =>
    (adamsConormal p N).twistTerm (adamsGenerator p N)
      ((ModuleCat.uliftFunctor.{u + 1, u} C).obj (M.classes (j + 1)))
        (ULift.up (classBockstein M j y.down))) hc
  exact congrArg (t.map (E (j + 1)).inv) (h.trans h')

private def twistedTensor (U : X.AffineEtale) (w : (adamsForms p N f j).obj (op U))
    (ν : Λ (-(j : ℤ))) : (adamsTwistedForms p N f j).obj (op U) := w ⊗ₜ[C] ν

private theorem class_differential {U : X.AffineEtale} (M : Presentation N p (chartRing f U))
    (w : (adamsForms p N f j).obj (op U)) (ν : Λ (-(j : ℤ))) :
    classBockstein M j ((M.iso j).hom (twistedTensor p N f j U w ν)) = (M.iso (j + 1)).hom
      (twistedTensor p N f (j + 1) U (adamsDifferential p N f j (op U) w) (adamsRaise p N j ν)) :=
  classBockstein_iso M j w ν

private theorem twistedDifferential_section (U : X.AffineEtale)
    (w : (adamsForms p N f j).obj (op U)) (ν : Λ (-(j : ℤ))) :
    (twistedDifferential p N f j).hom.app (op ((Z).obj U))
        (adamsTwistedSections p N f j U (w ⊗ₜ[C] ν)) =
      (adamsTwistedSections p N f (j + 1) U
        (adamsDifferential p N f j (op U) w ⊗ₜ[C] adamsRaise p N j ν) ⊗ₜ[C] adamsGenerator p N :
          (twistedOmega Y (j + 1) 0).obj.obj (op ((Z).obj U)) ⊗[C] (adamsConormal p N).L) := by
  rw [adamsTwistedSections_tmul, adamsTwistedSections_tmul, ← adamsSections_differential,
    ← twistRaise_cast]
  rfl

private theorem chart_tmul (U : X.AffineEtale)
    (w : (adamsForms p N f j).obj (op U)) (ν : Λ (-(j : ℤ))) :
    (adamsSheafBockstein p N f j).hom.app (op ((Z).obj U))
        ((adamsHodgeTateIso p N f j).hom.hom.app (op ((Z).obj U))
          (adamsTwistedSections p N f j U (w ⊗ₜ[C] ν))) =
      (tensorFunctor (adamsConormal p N).L).map
        ((adamsHodgeTateIso p N f (j + 1)).hom.hom.app (op ((Z).obj U)))
          ((twistedDifferential p N f j).hom.app (op ((Z).obj U))
            (adamsTwistedSections p N f j U (w ⊗ₜ[C] ν))) := by
  let M := chartPresentation p N f
  let V := (Z).obj U
  let T := tensorFunctor (adamsConormal p N).L
  let z := twistedTensor p N f j U w ν
  let z' := twistedTensor p N f (j + 1) U (adamsDifferential p N f j (op U) w) (adamsRaise p N j ν)
  have h₁ := congrArg ((adamsSheafBockstein p N f j).hom.app (op V))
    (adamsHodgeTateIso_section p N f j M U z)
  have h₂ := adamsSectionBockstein_sheaf p N f j V ((chartClasses p N f (U := U) (M (op U)) j).inv
    (ULift.up (((M (op U)).iso j).hom z)))
  have h₃ := congrArg (T.map ((adamsToCohomologySheaf p N f (j + 1)).app (op V)))
    (adamsSectionBockstein_class p N f j (U := U) (M (op U))
      (((M (op U)).iso j).hom z))
  have h₄ := congrArg (fun c => (((adamsToCohomologySheaf p N f (j + 1)).app (op V)
    ((chartClasses p N f (U := U) (M (op U)) (j + 1)).inv (ULift.up c))) ⊗ₜ[C] adamsGenerator p N :
      (adamsCohomologySheaf p N f (j + 1)).obj.obj (op V) ⊗[C] (adamsConormal p N).L))
        (class_differential p N f j (U := U) (M (op U)) w ν)
  have h₅ := congrArg (fun y => (y ⊗ₜ[C] adamsGenerator p N :
      (adamsCohomologySheaf p N f (j + 1)).obj.obj (op V) ⊗[C] (adamsConormal p N).L))
        (adamsHodgeTateIso_section p N f (j + 1) M U z').symm
  have h₆ := congrArg (T.map ((adamsHodgeTateIso p N f (j + 1)).hom.hom.app (op V)))
    (twistedDifferential_section p N f j U w ν).symm
  exact h₁.trans (h₂.symm.trans (h₃.trans (h₄.trans (h₅.trans h₆))))

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. On an induced chart `U_p^(1)` the Hodge–Tate
isomorphism carries the differential of twisted forms to the Bockstein, for all sections. -/
theorem adamsBockstein_chart (U : X.AffineEtale)
    (x : (twistedOmega Y j 0).obj.obj (op ((Z).obj U))) :
    (adamsSheafBockstein p N f j).hom.app (op ((Z).obj U))
        ((adamsHodgeTateIso p N f j).hom.hom.app (op ((Z).obj U)) x) =
      (tensorFunctor (adamsConormal p N).L).map
        ((adamsHodgeTateIso p N f (j + 1)).hom.hom.app (op ((Z).obj U)))
          ((twistedDifferential p N f j).hom.app (op ((Z).obj U)) x) := by
  obtain ⟨z, rfl⟩ := (adamsTwistedSections p N f j U).surjective x
  let a := (adamsTwistedSections p N f j U).toLinearMap
  exact LinearMap.congr_fun (TensorProduct.ext'
    (g := ((adamsSheafBockstein p N f j).hom.app (op ((Z).obj U))).hom.comp
      (((adamsHodgeTateIso p N f j).hom.hom.app (op ((Z).obj U))).hom.comp a))
    (h := ((tensorFunctor (adamsConormal p N).L).map
      ((adamsHodgeTateIso p N f (j + 1)).hom.hom.app (op ((Z).obj U)))).hom.comp
        (((twistedDifferential p N f j).hom.app (op ((Z).obj U))).hom.comp a))
    (chart_tmul p N f j U)) z

attribute [local instance] adamsCharts_coverDense adamsCharts_locallyFull

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The Bockstein of the conormal triangle is the
differential of continuous forms: under the Hodge–Tate isomorphisms `Ω̂ʲ ⊗ L_J^(-j) ≅ Hʲ(K̄)` the map
`β : Hʲ(K̄) ⟶ Hʲ⁺¹(K̄) ⊗ L_J` is `ω ⊗ ν ↦ (dω ⊗ [d_p]^∨ ν) ⊗ [d_p]`. This is an equation of maps of
sheaves on the full formal étale site of the Adams pullback, in every degree and with no sign. -/
theorem adamsHodgeTateIso_bockstein :
    (adamsHodgeTateIso p N f j).hom ≫ adamsSheafBockstein p N f j =
      twistedDifferential p N f j ≫
        (sheafCompose (JEt Y) (tensorFunctor (adamsConormal p N).L)).map
          (adamsHodgeTateIso p N f (j + 1)).hom := by
  apply Sheaf.hom_ext
  refine ((Z).whiskerLeft_obj_map_bijective_of_isCoverDense (K := JEt Y) _ _
    (((sheafCompose (JEt Y) (tensorFunctor (adamsConormal p N).L)).obj
      (adamsCohomologySheaf p N f (j + 1))).property)).injective ?_
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact adamsBockstein_chart p N f j U.unop

/-- The Bockstein on the class of any section of twisted forms, on any formal étale chart. -/
theorem adamsHodgeTateIso_bockstein_apply (V : (FormalEt Y)ᵒᵖ)
    (x : (twistedOmega Y j 0).obj.obj V) :
    (adamsSheafBockstein p N f j).hom.app V ((adamsHodgeTateIso p N f j).hom.hom.app V x) =
      (tensorFunctor (adamsConormal p N).L).map ((adamsHodgeTateIso p N f (j + 1)).hom.hom.app V)
        ((twistedDifferential p N f j).hom.app V x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun t => t.hom) (adamsHodgeTateIso_bockstein p N f j)) V) x

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210, the formula `df ↦ β (f)` with its conormal
factors, on any formal étale chart. If `μ ∈ L_J^(-j-1)` and `l ∈ L_J` contract to the twist of `ω`,
then `β (ω ⊗ μ(l)) = (dω ⊗ μ) ⊗ l`. No generator of `J` is chosen. -/
theorem adamsBockstein_contract (V : (FormalEt Y)ᵒᵖ) (s : (omegaHat Y j).obj.obj V)
    (μ : Λ (0 - ((j + 1 : ℕ) : ℤ))) (l : (adamsConormal p N).L) :
    (adamsSheafBockstein p N f j).hom.app V
        ((adamsHodgeTateIso p N f j).hom.hom.app V (s ⊗ₜ[C] twistContract p N j μ l)) =
      ((adamsHodgeTateIso p N f (j + 1)).hom.hom.app V ((omegaD j Y).hom.app V s ⊗ₜ[C] μ) ⊗ₜ[C] l :
        (adamsCohomologySheaf p N f (j + 1)).obj.obj V ⊗[C] (adamsConormal p N).L) :=
  (adamsHodgeTateIso_bockstein_apply p N f j V _).trans
    (congrArg ((tensorFunctor (adamsConormal p N).L).map
      ((adamsHodgeTateIso p N f (j + 1)).hom.hom.app V))
        (twistedDifferential_contract p N f j V s μ l))

end Charts

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
