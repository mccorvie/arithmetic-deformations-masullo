module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartClasses

/-!
# The cup product on the Hodge–Tate cohomology of induced charts

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17362–17384).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Construction 4.9 and Theorem 6.3.

Let `U_p^(1)` be the formal chart induced by an affine étale chart `U` of `X`. The derived sections
of the Hodge–Tate complex on `U_p^(1)` are computed by the quotient cochains of an Adams diagonal.
The Alexander–Whitney product of these cochains gives a bilinear product on
`V ↦ Hʲ(RΓ(V, -))`. It does not depend on the presentation of `U`, and it respects restriction.
Differential forms do not enter the definition. That the comparison with twisted forms carries the
wedge product to this product is a theorem.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open CechCochains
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

section Lift

/-- Lifting a module to a higher universe does not change its elements. -/
@[expose] def unlift {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    (ModuleCat.uliftFunctor.{u + 1, u} R).obj M ≃ₗ[R] M := ULift.moduleEquiv

end Lift

section Presented

variable {p N f} {R : CommAlgCat.{u} (A ⧸ G.I)}

/-- The classes of a presentation, as a module over the residue ring of the completed prism. -/
@[expose] def classModule (M : Presentation N p R) (j : ℕ) : ModuleCat.{u} C := M.classes j

/-- The cup product on the classes of a presentation, induced by the Alexander–Whitney product of
quotient cochains of its Adams diagonal. -/
@[expose] def classCup (M : Presentation N p R) {i j n : ℕ} (h : i + j = n) :
    classModule M i →ₗ[C] classModule M j →ₗ[C] classModule M n :=
  cup (M.D.algebras ⋙ cartierFibre J) h

theorem classCup_product (M : Presentation N p R) (i j : ℕ) (x : M.classes i) (y : M.classes j) :
    classCup M (rfl : i + j = i + j) x y = M.product i j x y := by rfl

end Presented

variable {U V : X.AffineEtale} (M : Presentation N p (chartRing f U)) [Smooth f]

/-- The identification `chartClasses`, as a linear equivalence without the change of universe. -/
@[expose] def chartClassEquiv (j : ℕ) : HH j U ≃ₗ[C] classModule M j :=
  (chartClasses p N f M j).toLinearEquiv.trans (unlift (classModule M j))

theorem chartClassEquiv_apply (j : ℕ) (x : HH j U) :
    chartClassEquiv p N f M j x = ((chartClasses p N f M j).hom x).down := by rfl

/-- The product computed with a given presentation of the chart. -/
@[expose] def presentedCup {i j n : ℕ} (h : i + j = n) : HH i U →ₗ[C] HH j U →ₗ[C] HH n U :=
  ((classCup M h).compl₁₂ (chartClassEquiv p N f M i).toLinearMap
    (chartClassEquiv p N f M j).toLinearMap).compr₂ (chartClassEquiv p N f M n).symm.toLinearMap

theorem presentedCup_classes {i j n : ℕ} (h : i + j = n) (x : HH i U) (y : HH j U) :
    chartClassEquiv p N f M n (presentedCup p N f M h x y) =
      classCup M h (chartClassEquiv p N f M i x) (chartClassEquiv p N f M j y) :=
  (chartClassEquiv p N f M n).apply_symm_apply _


theorem presentedCup_ext {j : ℕ} {x y : HH j U}
    (h : chartClassEquiv p N f M j x = chartClassEquiv p N f M j y) : x = y :=
  (chartClassEquiv p N f M j).injective h

/-- Restriction between induced charts, read on the classes of two presentations. -/
theorem chartClassEquiv_restrict (r : U ⟶ V) (M' : Presentation N p (chartRing f V)) (j : ℕ)
    (x : HH j V) :
    chartClassEquiv p N f M j ((chartCohomology p N f j).map ((Z).map r).op x) =
      M'.map M (chartRingMap f r) j (chartClassEquiv p N f M' j x) :=
  congrArg ULift.down (ConcreteCategory.congr_hom (chartClasses_restrict p N f M r M' j) x)

/-- Change of presentation, read on classes. -/
theorem chartClassEquiv_change (M' : Presentation N p (chartRing f U)) (j : ℕ) (x : HH j U) :
    chartClassEquiv p N f M' j x = M.map M' (AlgHom.id _ _) j (chartClassEquiv p N f M j x) :=
  congrArg ULift.down (ConcreteCategory.congr_hom (chartClasses_change p N f M M' j) x)

omit [Smooth f] in
/-- Maps of algebras respect the products of classes, for independent presentations. -/
theorem classCup_map {W : X.AffineEtale} (M' : Presentation N p (chartRing f W))
    (ρ : chartRing f U →ₐ[A ⧸ G.I] chartRing f W) {i j n : ℕ} (h : i + j = n)
    (x : classModule M i) (y : classModule M j) :
    M.map M' ρ n (classCup M h x y) = classCup M' h (M.map M' ρ i x) (M.map M' ρ j y) := by
  subst h
  exact M.map_product M' ρ i j x y

/-- The product does not depend on the presentation used to compute it. -/
theorem presentedCup_change (M' : Presentation N p (chartRing f U)) {i j n : ℕ} (h : i + j = n) :
    presentedCup p N f M' h = presentedCup p N f M h := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => presentedCup_ext p N f M' ?_
  refine (presentedCup_classes p N f M' h x y).trans ?_
  refine Eq.trans ?_ (chartClassEquiv_change p N f M M' n _).symm
  refine Eq.trans ?_ (congrArg (M.map M' (AlgHom.id _ _) n)
    (presentedCup_classes p N f M h x y)).symm
  refine Eq.trans ?_ (classCup_map p N f M M' (AlgHom.id _ _) h _ _).symm
  exact congrArg₂ (fun a b => classCup M' h a b) (chartClassEquiv_change p N f M M' i x)
    (chartClassEquiv_change p N f M M' j y)

/-- The product respects restriction along every map of induced charts, for presentations chosen
independently on the two charts. -/
theorem presentedCup_restrict (r : U ⟶ V) (M' : Presentation N p (chartRing f V)) {i j n : ℕ}
    (h : i + j = n) (x : HH i V) (y : HH j V) :
    (chartCohomology p N f n).map ((Z).map r).op (presentedCup p N f M' h x y) =
      presentedCup p N f M h ((chartCohomology p N f i).map ((Z).map r).op x)
        ((chartCohomology p N f j).map ((Z).map r).op y) := by
  refine presentedCup_ext p N f M ?_
  refine (chartClassEquiv_restrict p N f M r M' n _).trans ?_
  refine (congrArg (M'.map M (chartRingMap f r) n) (presentedCup_classes p N f M' h x y)).trans ?_
  refine (classCup_map p N f M' M (chartRingMap f r) h _ _).trans ?_
  refine Eq.trans ?_ (presentedCup_classes p N f M h _ _).symm
  exact congrArg₂ (fun a b => classCup M h a b) (chartClassEquiv_restrict p N f M r M' i x).symm
    (chartClassEquiv_restrict p N f M r M' j y).symm

section Intrinsic

variable (U) in
/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The cup product on the cohomology of the
derived sections of the Hodge–Tate complex on the induced chart `U_p^(1)`. It is the product of
quotient cochains of the Adams diagonal, for the presentations `chartPresentation`. By
`chartCup_eq` any other presentation gives the same product. -/
@[expose] def chartCup {i j n : ℕ} (h : i + j = n) : HH i U →ₗ[C] HH j U →ₗ[C] HH n U :=
  presentedCup p N f (U := U) (chartPresentation p N f (op U)) h

/-- Independence of the presentation of the chart. -/
theorem chartCup_eq {i j n : ℕ} (h : i + j = n) :
    chartCup p N f U h = presentedCup p N f M h :=
  presentedCup_change p N f M _ h

/-- On the classes of any presentation the product is the product `cup` of cochains. -/
theorem chartCup_classes {i j n : ℕ} (h : i + j = n) (x : HH i U) (y : HH j U) :
    chartClassEquiv p N f M n (chartCup p N f U h x y) =
      classCup M h (chartClassEquiv p N f M i x) (chartClassEquiv p N f M j y) := by
  rw [chartCup_eq p N f M h]
  exact presentedCup_classes p N f M h x y

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The cup product respects restriction along the
map of induced charts given by any map of affine étale charts of `X`. This includes the projections
from a common refinement. -/
theorem chartCup_restrict (r : U ⟶ V) {i j n : ℕ} (h : i + j = n) (x : HH i V) (y : HH j V) :
    (chartCohomology p N f n).map ((Z).map r).op (chartCup p N f V h x y) =
      chartCup p N f U h ((chartCohomology p N f i).map ((Z).map r).op x)
        ((chartCohomology p N f j).map ((Z).map r).op y) :=
  presentedCup_restrict p N f _ r _ h x y

theorem chartCup_assoc {i j k l m n : ℕ} (h : i + j = l) (h' : j + k = m) (hn : l + k = n)
    (hn' : i + m = n) (x : HH i U) (y : HH j U) (z : HH k U) :
    chartCup p N f U hn (chartCup p N f U h x y) z =
      chartCup p N f U hn' x (chartCup p N f U h' y z) := by
  let M := chartPresentation p N f (op U)
  refine presentedCup_ext p N f (U := U) M ?_
  refine (chartCup_classes p N f M hn _ z).trans ?_
  refine (congrArg (fun a => classCup M hn a _) (chartCup_classes p N f M h x y)).trans ?_
  refine Eq.trans ?_ (chartCup_classes p N f M hn' x _).symm
  refine Eq.trans ?_ (congrArg (classCup M hn' _) (chartCup_classes p N f M h' y z)).symm
  exact cup_assoc (M.D.algebras ⋙ cartierFibre J) h h' hn _ _ _

end Intrinsic

end Masullo.ADIV.PrimeComparison.HodgeTateChart
