module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Forms

/-!
# Ordered products of Bocksteins on induced charts

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17362–17384). On an induced chart `U_p^(1)` with
`U = Spec R`, every `x` in `R` has a class in degree zero, and the Bockstein of the conormal
triangle sends it to a class in degree one tensored with the class of `d_p`. The comparison sends
`t dx₁ ∧ ⋯ ∧ dxₙ ⊗ λ₁ ⊗ ⋯ ⊗ λₙ` to the ordered cup product of these classes of degree one,
multiplied by `t` and by the contractions of the dual factors `λᵢ` with the class of `d_p`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite Simplicial
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup HodgeTateForms HomologicalComplex
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open SiteSquare CechCochains Masullo.Foundations.PrismaticSite.SectionModels
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "J" => Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
local notation "Z" => adamsCharts p N f
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "HH" j:arg U:arg =>
  ModuleCat.carrier (Functor.obj (chartCohomology p N f j) (op (Functor.obj (Z) U)))

open HodgeTateBockstein

local notation "A₀" => A ⧸ G.I
local notation "dual" => Module.Dual (CompletedBase G p ⧸ J) (Ideal.Cotangent J)
local notation "C₀" => CompletedBase G p ⧸ J

section Classes

variable {U : X.AffineEtale} [Smooth f]

local notation "FF" j:arg =>
  ModuleCat.carrier (Functor.obj (adamsTwistedForms p N f j) (op U))

/-- The ordered cup product of classes of degree one, with a last factor of degree zero. -/
@[expose] def orderedCup (e : HH 0 U) : (n : ℕ) → (Fin n → HH 1 U) → HH n U :=
  Nat.rec (motive := fun n => (Fin n → HH 1 U) → HH n U) (fun _ => e)
    (fun n c v => chartCup p N f U (Nat.add_comm 1 n) (v 0) (c (Fin.tail v)))

theorem orderedCup_zero (e : HH 0 U) (v : Fin 0 → HH 1 U) : orderedCup p N f e 0 v = e := by rfl

theorem orderedCup_succ (e : HH 0 U) (n : ℕ) (v : Fin (n + 1) → HH 1 U) :
    orderedCup p N f e (n + 1) v =
      chartCup p N f U (Nat.add_comm 1 n) (v 0) (orderedCup p N f e n (Fin.tail v)) := by rfl

/-- On the classes of a presentation the ordered cup product is the ordered product of cochains. -/
theorem orderedCup_classes (M : Presentation N p (chartRing f U)) (e : HH 0 U) (n : ℕ)
    (v : Fin n → HH 1 U) : chartClassEquiv p N f M n (orderedCup p N f e n v) =
      products (M.D.algebras ⋙ cartierFibre J) (chartClassEquiv p N f M 0 e) n
        (fun i => chartClassEquiv p N f M 1 (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (chartCup_classes p N f M (Nat.add_comm 1 n) (v 0) _).trans
      (congrArg (classCup M (Nat.add_comm 1 n) _) (ih (Fin.tail v)))

/-- The ordered cup product respects restriction between induced charts. -/
theorem orderedCup_restrict {V : X.AffineEtale} (s : U ⟶ V) (e : HH 0 V) (n : ℕ)
    (v : Fin n → HH 1 V) :
    (chartCohomology p N f n).map ((Z).map s).op (orderedCup p N f e n v) =
      orderedCup p N f ((chartCohomology p N f 0).map ((Z).map s).op e) n
        (fun i => (chartCohomology p N f 1).map ((Z).map s).op (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (chartCup_restrict p N f s (Nat.add_comm 1 n) (v 0) _).trans
      (congrArg (chartCup p N f U (Nat.add_comm 1 n) _) (ih (Fin.tail v)))

variable (U) in
/-- The class in degree zero of a function on the chart, by the marking of the Adams diagonal. -/
@[expose] def functionClass (t : chartRing f U) : HH 0 U :=
  let M := chartPresentation p N f (op U)
  (chartClassEquiv p N f (U := U) M 0).symm
    (structureMap M.D (pullbackCoordinate G (chartRing f U) p t))

variable (U) in
/-- The class in degree one of a function on the chart: the Bockstein of its class in degree zero,
divided by the class of `d_p`. -/
@[expose] def bocksteinClass (t : chartRing f U) : HH 1 U :=
  let M := chartPresentation p N f (op U)
  (chartClassEquiv p N f (U := U) M 1).symm (beta M.D (pullbackCoordinate G (chartRing f U) p t))

/-- The twisted form `t dx₁ ∧ ⋯ ∧ dxₙ ⊗ λ₁ ⊗ ⋯ ⊗ λₙ` on an induced chart. -/
@[expose] def symbolForm (n : ℕ) (t : chartRing f U) (v : Fin n → chartRing f U)
    (l : Fin n → dual) : FF n :=
  letI : Algebra A₀ C₀ := (completedResidue G p).toAlgebra
  let z : AdicCompletion (Ideal.span {(p.val : C₀)})
        (C₀ ⊗[A₀] (⋀[chartRing f U]^n (KaehlerDifferential A₀ (chartRing f U)))) ⊗[C₀]
      linePower (ModuleCat.of C₀ (Ideal.Cotangent J)) (-(n : ℤ)) :=
    AdicCompletion.of (Ideal.span {(p.val : C₀)}) _ (1 ⊗ₜ[A₀]
      (t • exteriorPower.ιMulti (chartRing f U) n
        (fun i => KaehlerDifferential.D A₀ (chartRing f U) (v i)))) ⊗ₜ[C₀] dualTensor G p n l
  z

/-- The product of the contractions of dual factors with the class of `d_p`. -/
@[expose] def contraction (n : ℕ) (l : Fin n → dual) : C :=
  let c : C₀ := ∏ i, l i ((J).toCotangent (generator N p))
  c

/-- The affine comparison on the form `t dx₁ ∧ ⋯ ∧ dxₙ ⊗ λ₁ ⊗ ⋯ ⊗ λₙ`, for any presentation. -/
theorem formClass_symbol (M : Presentation N p (chartRing f U)) (n : ℕ) (t : chartRing f U)
    (v : Fin n → chartRing f U) (l : Fin n → dual) :
    chartClassEquiv p N f M n (formClass p N f U n (symbolForm p N f n t v l)) =
      contraction p N n l •
        classCup M (Nat.zero_add n) (structureMap M.D (pullbackCoordinate G (chartRing f U) p t))
          (products (M.D.algebras ⋙ cartierFibre J) (structureMap M.D 1) n
            (fun i => beta M.D (pullbackCoordinate G (chartRing f U) p (v i)))) := by
  let := (completedResidue G p).toAlgebra
  refine (formClass_classes p N f U M n _).trans ?_
  rw [M.iso_hom]
  refine (comparison_symbol M.D M.hD n t v l).trans ?_
  exact congrArg (fun a : classModule M n => contraction p N n l • a)
    (structure_cup M.D n (pullbackCoordinate G (chartRing f U) p t) _).symm

private theorem unit_symbol (M : Presentation N p (chartRing f U)) (t : chartRing f U)
    (v : Fin 0 → chartRing f U) (l : Fin 0 → dual) :
    chartClassEquiv p N f M 0 (formClass p N f U 0 (symbolForm p N f 0 t v l)) =
      structureMap M.D (pullbackCoordinate G (chartRing f U) p t) := by
  refine (formClass_symbol p N f M 0 t v l).trans ?_
  have h : contraction p N 0 l = 1 := Fin.prod_univ_zero _
  rw [h, one_smul]
  exact cup_unit M.D 0 _

/-- In degree zero the comparison sends a function to its class. -/
theorem formClass_function (t : chartRing f U) (v : Fin 0 → chartRing f U) (l : Fin 0 → dual) :
    formClass p N f U 0 (symbolForm p N f 0 t v l) = functionClass p N f U t :=
  (chartClassEquiv p N f (U := U) (chartPresentation p N f (op U)) 0).injective
    ((unit_symbol p N f _ t v l).trans (LinearEquiv.apply_symm_apply _ _).symm)

/-- The class of a function does not depend on the presentation. -/
theorem functionClass_classes (M : Presentation N p (chartRing f U)) (t : chartRing f U) :
    chartClassEquiv p N f M 0 (functionClass p N f U t) =
      structureMap M.D (pullbackCoordinate G (chartRing f U) p t) :=
  (congrArg (chartClassEquiv p N f M 0) (formClass_function p N f t Fin.elim0 Fin.elim0)).symm.trans
    (unit_symbol p N f M t _ _)

/-- A dual conormal factor with value one on the class of `d_p`. -/
theorem exists_dual : ∃ l : dual, l ((J).toCotangent (generator N p)) = 1 := by
  refine ⟨(HodgeTateForms.conormal N p).symm.toLinearMap, ?_⟩
  rw [← conormal_one]
  exact (HodgeTateForms.conormal N p).symm_apply_apply 1

private theorem differential_symbol (M : Presentation N p (chartRing f U)) (t : chartRing f U)
    (l : dual) (hl : l ((J).toCotangent (generator N p)) = 1) :
    chartClassEquiv p N f M 1 (formClass p N f U 1 (symbolForm p N f 1 1 (fun _ => t)
      (fun _ => l))) = beta M.D (pullbackCoordinate G (chartRing f U) p t) := by
  refine (formClass_symbol p N f M 1 1 _ _).trans ?_
  have h : contraction p N 1 (fun _ => l) = 1 := (Fin.prod_univ_one _).trans hl
  rw [h, one_smul, map_one]
  exact (unit_cup M.D 1 _).trans (cup_unit M.D 1 _)

/-- In degree one the comparison sends `dx ⊗ λ`, with `λ` of value one on the class of `d_p`, to the
Bockstein of `x`. -/
theorem formClass_differential (t : chartRing f U) (l : dual)
    (hl : l ((J).toCotangent (generator N p)) = 1) :
    formClass p N f U 1 (symbolForm p N f 1 1 (fun _ => t) (fun _ => l)) =
      bocksteinClass p N f U t :=
  (chartClassEquiv p N f (U := U) (chartPresentation p N f (op U)) 1).injective
    ((differential_symbol p N f _ t l hl).trans (LinearEquiv.apply_symm_apply _ _).symm)

/-- The Bockstein class of a function does not depend on the presentation. -/
theorem bocksteinClass_classes (M : Presentation N p (chartRing f U)) (t : chartRing f U) :
    chartClassEquiv p N f M 1 (bocksteinClass p N f U t) =
      beta M.D (pullbackCoordinate G (chartRing f U) p t) := by
  obtain ⟨l, hl⟩ := exists_dual (G := G) p N
  exact (congrArg (chartClassEquiv p N f M 1) (formClass_differential p N f t l hl)).symm.trans
    (differential_symbol p N f M t l hl)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The Bockstein of the conormal triangle, on the
derived sections over the induced chart `U_p^(1)`, sends the class of a function to its class
`bocksteinClass`, tensored with the class of `d_p`. -/
theorem functionClass_bockstein (t : chartRing f U) :
    (adamsSectionBockstein p N f 0).app (op ((Z).obj U)) (functionClass p N f U t) =
      (adamsConormal p N).twistTerm (adamsGenerator p N) _ (bocksteinClass p N f U t) := by
  let M := chartPresentation p N f (op U)
  let c := adamsConormal p N
  let e := chartClasses p N f (U := U) M (0 + 1)
  have h := chartClasses_bockstein p N f (U := U) M 0 (functionClass p N f U t)
  have hi : Function.Injective (c.twist.map e.hom) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1
  refine hi (h.trans ?_)
  refine Eq.trans ?_ (c.twistTerm_map (adamsGenerator p N) e.hom (bocksteinClass p N f U t)).symm
  refine congrArg (c.twistTerm (adamsGenerator p N) _) (congrArg ULift.up ?_)
  refine Eq.trans ?_ (bocksteinClass_classes p N f (U := U) M t).symm
  refine Eq.trans ?_ (beta_eq M.D _).symm
  exact congrArg (classBockstein M 0) (functionClass_classes p N f (U := U) M t)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. On an induced chart the comparison sends
`t dx₁ ∧ ⋯ ∧ dxₙ ⊗ λ₁ ⊗ ⋯ ⊗ λₙ` to the cup product, in this order, of the Bockstein classes of
`x₁, …, xₙ`. It is multiplied by the class of `t` and by the contractions of the dual factors with
the class of `d_p`. -/
theorem chartHodgeTate_products (n : ℕ) (t : chartRing f U) (v : Fin n → chartRing f U)
    (l : Fin n → dual) :
    (chartHodgeTate p N f n).hom.app (op U)
        (adamsTwistedSections p N f n U (symbolForm p N f n t v l)) =
      contraction p N n l • chartCup p N f U (Nat.zero_add n) (functionClass p N f U t)
        (orderedCup p N f (functionClass p N f U 1) n (fun i => bocksteinClass p N f U (v i))) := by
  let M := chartPresentation p N f (op U)
  refine presentedCup_ext p N f (U := U) M ?_
  refine (formClass_symbol p N f (U := U) M n t v l).trans ?_
  refine Eq.trans (congrArg (fun a : classModule M n => contraction p N n l • a) ?_)
    ((chartClassEquiv p N f (U := U) M n).map_smul _ _).symm
  refine Eq.trans ?_ (chartCup_classes p N f (U := U) M (Nat.zero_add n) _ _).symm
  refine congrArg₂ (fun a b => classCup M (Nat.zero_add n) a b)
    (functionClass_classes p N f (U := U) M t).symm ?_
  refine Eq.trans ?_ (orderedCup_classes p N f (U := U) M _ n _).symm
  refine congrArg₂ (fun a b => products (M.D.algebras ⋙ cartierFibre J) a n b) ?_
    (funext fun i => (bocksteinClass_classes p N f (U := U) M (v i)).symm)
  exact (congrArg (structureMap M.D) (map_one _)).symm.trans
    (functionClass_classes p N f (U := U) M 1).symm

/-- The class of the constant function `1` is a left unit. -/
theorem chartCup_one_left (n : ℕ) (x : HH n U) :
    chartCup p N f U (Nat.zero_add n) (functionClass p N f U 1) x = x := by
  let M := chartPresentation p N f (op U)
  refine presentedCup_ext p N f (U := U) M ?_
  refine (chartCup_classes p N f (U := U) M (Nat.zero_add n) _ x).trans ?_
  refine (congrArg (fun a => classCup M (Nat.zero_add n) a _)
    ((functionClass_classes p N f (U := U) M 1).trans
      (congrArg (structureMap M.D) (map_one _)))).trans ?_
  exact unit_cup M.D n _

/-- The class of the constant function `1` is a right unit. -/
theorem chartCup_one_right (n : ℕ) (x : HH n U) :
    chartCup p N f U (Nat.add_zero n) x (functionClass p N f U 1) = x := by
  let M := chartPresentation p N f (op U)
  refine presentedCup_ext p N f (U := U) M ?_
  refine (chartCup_classes p N f (U := U) M (Nat.add_zero n) x _).trans ?_
  refine (congrArg (fun a => classCup M (Nat.add_zero n) _ a)
    ((functionClass_classes p N f (U := U) M 1).trans
      (congrArg (structureMap M.D) (map_one _)))).trans ?_
  exact cup_unit M.D n _

/-- Restriction of the form `t dx₁ ∧ ⋯ ∧ dxₙ ⊗ λ₁ ⊗ ⋯ ⊗ λₙ` between induced charts. -/
theorem symbolForm_restrict {V : X.AffineEtale} (s : U ⟶ V) (n : ℕ) (t : chartRing f V)
    (v : Fin n → chartRing f V) (l : Fin n → dual) :
    (adamsTwistedForms p N f n).map s.op (symbolForm p N f n t v l) =
      symbolForm p N f n (chartRingMap f s t) (fun i => chartRingMap f s (v i)) l := by
  let := (completedResidue G p).toAlgebra
  refine (adamsTwistedForms_map p N f n s.op _ _).trans ?_
  refine congrArg (fun z : AdicCompletion (Ideal.span {(p.val : C₀)})
    (C₀ ⊗[A₀] (⋀[chartRing f U]^n (KaehlerDifferential A₀ (chartRing f U)))) =>
      z ⊗ₜ[C₀] dualTensor G p n l) ?_
  refine (restrict_apply (chartRingMap f s) n (Ideal.span {(p.val : C₀)}) _).trans ?_
  rw [pullForms_smul, pullForms_apply]

/-- Classes of functions respect restriction between induced charts. -/
theorem functionClass_restrict {V : X.AffineEtale} (s : U ⟶ V) (t : chartRing f V) :
    (chartCohomology p N f 0).map ((Z).map s).op (functionClass p N f V t) =
      functionClass p N f U (chartRingMap f s t) := by
  have l : Fin 0 → dual := Fin.elim0
  refine (congrArg ((chartCohomology p N f 0).map ((Z).map s).op)
    (formClass_function p N f t Fin.elim0 l)).symm.trans ?_
  refine (formClass_restrict p N f s 0 _).trans ?_
  exact (congrArg (formClass p N f U 0) (symbolForm_restrict p N f s 0 t _ l)).trans
    (formClass_function p N f _ _ l)

/-- Bockstein classes of functions respect restriction between induced charts. -/
theorem bocksteinClass_restrict {V : X.AffineEtale} (s : U ⟶ V) (t : chartRing f V) :
    (chartCohomology p N f 1).map ((Z).map s).op (bocksteinClass p N f V t) =
      bocksteinClass p N f U (chartRingMap f s t) := by
  obtain ⟨l, hl⟩ := exists_dual (G := G) p N
  refine (congrArg ((chartCohomology p N f 1).map ((Z).map s).op)
    (formClass_differential p N f t l hl)).symm.trans ?_
  refine (formClass_restrict p N f s 1 _).trans ?_
  refine (congrArg (formClass p N f U 1) (symbolForm_restrict p N f s 1 1 _ _)).trans ?_
  rw [map_one]
  exact formClass_differential p N f _ l hl

end Classes

end Masullo.ADIV.PrimeComparison.HodgeTateChart
