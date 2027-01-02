module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Uncompleted
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateDifferential_Uncompleted

/-!
# The structure map `𝒪 ⟶ H⁰` by cochains

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17362–17385).

On an induced chart `U_p^(1)` a function `t` of `U` has the class `functionClass` in degree zero. It
is the class of the cocycle given by the marking of an Adams diagonal. We show that there is exactly
one map of sheaves `𝒪 = Ω̂⁰ ⟶ H⁰(K̄)` with these values. It is called `structureUnit`. Its
characterization does not mention the Hodge–Tate comparison. The comparison of degree zero is used to
prove existence, and to see that the sections of the cohomology sheaves on induced charts are
`p`-adically separated.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCanonical

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison.HodgeTateChart Masullo.ADIV.PrimeComparison.HodgeTateBockstein
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "A₀" => A ⧸ G.I
local notation "J" => Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
local notation "Z" => adamsCharts p N f
local notation "Y" => adamsOver p N f
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "Λ" n:arg => linePower (conormal (completedBP p N)) n
local notation "SH" j:arg V:arg =>
  ModuleCat.carrier (Functor.obj (ObjectProperty.FullSubcategory.obj (adamsCohomologySheaf p N f j))
    (op V))

section Lines

/-- The contraction of all dual factors with the class of `d_p`, as an isomorphism of the twist of
`Ω̂ⁿ` with the residue ring. -/
@[expose] def twistContraction (n : ℕ) : Λ (-(n : ℤ)) ≃ₗ[C] C := contractPower N p n

theorem twistContraction_empty : twistContraction p N 0 (emptyTensor p N) = 1 :=
  (contractPower_apply N p 0 _).trans (Fin.prod_univ_zero _)

/-- Every twist of `Ω̂⁰` is a multiple of the empty twist. -/
theorem exists_smul_emptyTwist (ν : Λ (0 - ((0 : ℕ) : ℤ))) : ∃ c : C, ν = c • emptyTwist p N := by
  obtain ⟨κ, rfl⟩ := (linePowerCast (conormal (completedBP p N))
    (zero_sub ((0 : ℕ) : ℤ)).symm).surjective ν
  refine ⟨twistContraction p N 0 κ, ?_⟩
  rw [emptyTwist, ← map_smul]
  refine congrArg _ ((twistContraction p N 0).injective ?_)
  rw [map_smul, twistContraction_empty, smul_eq_mul, mul_one]

end Lines

section Density

private theorem completedForms_ext {k S R : Type u} [CommRing k] [CommRing S] [CommRing R]
    [Algebra k S] [Algebra k R] {T : Type*} [AddCommGroup T] [Module S T] (n : ℕ) (s : S)
    (e : AdicCompletion (Ideal.span {s}) (S ⊗[k] (⋀[R]^n (KaehlerDifferential k R))) ≃ₗ[S] T)
    {g g' : AdicCompletion (Ideal.span {s}) (S ⊗[k] (⋀[R]^n (KaehlerDifferential k R))) →ₗ[S] T}
    (h : ∀ (t : R) (v : Fin n → R),
      g (AdicCompletion.of _ _ (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R n
        (fun i => KaehlerDifferential.D k R (v i))))) =
      g' (AdicCompletion.of _ _ (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R n
        (fun i => KaehlerDifferential.D k R (v i)))))) : g = g' := by
  have : IsHausdorff (Ideal.span {s})
      (AdicCompletion (Ideal.span {s}) (S ⊗[k] (⋀[R]^n (KaehlerDifferential k R)))) :=
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton s)).toIsHausdorff
  let i : (⋀[R]^n (KaehlerDifferential k R)) →+
      AdicCompletion (Ideal.span {s}) (S ⊗[k] (⋀[R]^n (KaehlerDifferential k R))) :=
    AddMonoidHom.mk' (fun y => AdicCompletion.of _ _ ((1 : S) ⊗ₜ[k] y)) fun y y' => by
      rw [TensorProduct.tmul_add, map_add]
  have ha : g.toAddMonoidHom.comp i = g'.toAddMonoidHom.comp i := forms_ext n h
  have h' := completedTensor_ext (k := k) s (e.symm.toLinearMap.comp g)
    (e.symm.toLinearMap.comp g') fun y => congrArg e.symm (DFunLike.congr_fun ha y)
  exact LinearMap.ext fun x => e.symm.injective (LinearMap.congr_fun h' x)

variable [Smooth f] (n : ℕ) (U : X.AffineEtale)

/-- On an induced chart the sections of the cohomology sheaf are isomorphic to a module of completed
forms. Only the consequence that they are `p`-adically separated is used. -/
private def separatedModel : (adamsForms p N f n).obj (op U) ≃ₗ[C] SH n ((Z).obj U) :=
  ((TensorProduct.rid C _).symm.trans
    (TensorProduct.congr (LinearEquiv.refl C _) (twistContraction p N n).symm)).trans
      ((adamsTwistedSections p N f n U).trans
        (((sheafToPresheaf _ _).mapIso (adamsHodgeTateIso p N f n)).app
          (op ((Z).obj U))).toLinearEquiv)

/-- Linear maps from the completed forms of an affine étale chart to the sections of the cohomology
sheaf agree if they agree on the forms `t dv₁ ∧ ⋯ ∧ dvₙ` of the chart, without completion. -/
theorem chartForms_ext {g g' : (adamsForms p N f n).obj (op U) →ₗ[C] SH n ((Z).obj U)}
    (h : ∀ (t : chartRing f U) (v : Fin n → chartRing f U),
      g (chartSymbol p N f n U t v) = g' (chartSymbol p N f n U t v)) : g = g' := by
  let := adamsAlgebra p N
  exact completedForms_ext n (p.val : C) (separatedModel p N f n U) h

end Density

section Structure

variable [Smooth f]

/-- A function `t` of the affine étale chart `U`, as a section of `𝒪 = Ω̂⁰` on `U_p^(1)`. -/
@[expose] def functionSection (U : X.AffineEtale) (t : chartRing f U) :
    (omegaHat Y 0).obj.obj (op ((Z).obj U)) :=
  adamsSections p N f 0 U (chartSymbol p N f 0 U t Fin.elim0)

/-- A map of sheaves `𝒪 ⟶ H⁰(K̄)` is the structure map if on every induced chart it sends each
function of the algebraic chart to its class of cochains of the Adams diagonal. -/
@[expose] def IsStructureMap (ε : omegaHat Y 0 ⟶ adamsCohomologySheaf p N f 0) : Prop :=
  ∀ (U : X.AffineEtale) (t : chartRing f U),
    ε.hom.app (op ((Z).obj U)) (functionSection p N f U t) =
      (adamsToCohomologySheaf p N f 0).app (op ((Z).obj U)) (functionClass p N f U t)

/-- The structure section of degree zero is the structure map. -/
theorem structureSection_isStructureMap : IsStructureMap p N f (structureSection p N f) := by
  intro U t
  have h := adamsTwistedSections_tmul p N f 0 U (chartSymbol p N f 0 U t Fin.elim0)
    (emptyTensor p N)
  refine (structureSection_app p N f _ _).trans ?_
  refine (congrArg ((adamsHodgeTateIso p N f 0).hom.hom.app (op ((Z).obj U))) h).symm.trans ?_
  refine (adamsHodgeTateIso_induced p N f U 0
    (adamsTwistedSections p N f 0 U (symbolForm p N f 0 t Fin.elim0 Fin.elim0))).trans ?_
  exact congrArg ((adamsToCohomologySheaf p N f 0).app (op ((Z).obj U)))
    (formClass_function p N f t Fin.elim0 Fin.elim0)

attribute [local instance] adamsCharts_coverDense adamsCharts_locallyFull

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. There is exactly one map of sheaves
`𝒪 ⟶ H⁰(K̄)` on the formal étale site of the Adams pullback which on induced charts sends functions
to their classes of cochains. -/
theorem structureMap_existsUnique :
    ∃! ε : omegaHat Y 0 ⟶ adamsCohomologySheaf p N f 0, IsStructureMap p N f ε := by
  refine ⟨structureSection p N f, structureSection_isStructureMap p N f, fun ε hε => ?_⟩
  apply Sheaf.hom_ext
  refine ((Z).whiskerLeft_obj_map_bijective_of_isCoverDense (K := JEt Y) _ _
    (adamsCohomologySheaf p N f 0).property).injective ?_
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (adamsSections p N f 0 U.unop).surjective x
  refine LinearMap.congr_fun (chartForms_ext p N f 0 U.unop
    (g := (ε.hom.app (op ((Z).obj U.unop))).hom.comp (adamsSections p N f 0 U.unop).toLinearMap)
    (g' := ((structureSection p N f).hom.app (op ((Z).obj U.unop))).hom.comp
      (adamsSections p N f 0 U.unop).toLinearMap) fun t v => ?_) z
  obtain rfl : v = Fin.elim0 := Subsingleton.elim _ _
  exact (hε U.unop t).trans (structureSection_isStructureMap p N f U.unop t).symm

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210, "the structure map from `𝒪_Y`". The map of
sheaves `𝒪 ⟶ H⁰(K̄)` characterized by `structureUnit_function`. -/
def structureUnit : omegaHat Y 0 ⟶ adamsCohomologySheaf p N f 0 :=
  (structureMap_existsUnique p N f).choose

theorem structureUnit_isStructureMap : IsStructureMap p N f (structureUnit p N f) :=
  (structureMap_existsUnique p N f).choose_spec.1

/-- On an induced chart the structure map sends a function to its class of cochains. -/
theorem structureUnit_function (U : X.AffineEtale) (t : chartRing f U) :
    (structureUnit p N f).hom.app (op ((Z).obj U)) (functionSection p N f U t) =
      (adamsToCohomologySheaf p N f 0).app (op ((Z).obj U)) (functionClass p N f U t) :=
  structureUnit_isStructureMap p N f U t

theorem structureUnit_unique (ε : omegaHat Y 0 ⟶ adamsCohomologySheaf p N f 0)
    (hε : IsStructureMap p N f ε) : ε = structureUnit p N f :=
  (structureMap_existsUnique p N f).unique hε (structureUnit_isStructureMap p N f)

/-- The Hodge–Tate isomorphism of degree zero with the empty twist is the structure map. -/
theorem structureSection_eq_structureUnit : structureSection p N f = structureUnit p N f :=
  structureUnit_unique p N f _ (structureSection_isStructureMap p N f)

end Structure

end Masullo.ADIV.PrimeComparison.HodgeTateCanonical
