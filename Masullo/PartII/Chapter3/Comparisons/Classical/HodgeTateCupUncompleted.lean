module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup
public import Masullo.PartII.Chapter3.Crystals.CompletionBridge
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.OriginalComparison
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Witnesses
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Etale

/-! # The Hodge–Tate comparison is canonical, over the uncompleted base

Paper: Complete Theorem II.3.8.3.1 (Hodge–Tate comparison), p. 209, TeX lines 17362–17368,
clause: *the comparison is canonical, given by `df ↦ β(f)` (the Bockstein) and products*.

§II.3.8.3 works over a **normalized global prism** in the sense of Definitions II.1.2.1.1 and
II.1.2.1.2, p. 140, that is over `AllOrders.Prism` with an `AllOrders.Normalized`: the base `A` is
*not* assumed `I`-adically complete. The completed base of the subsection is
`B = A_p = LΛ_(p,I) A`, with `J = J_p B` and `C = B/J` (Equation (II.3.7.1.1), p. 200).

The existing statements of this clause (`Masullo.ADIV.PrimeComparison.HodgeTateCup.comparison_symbol`
and the rest of `HodgeTateCup.lean`) are written over `Masullo.ADIV.GlobalPrism`, whose field
`complete` requires the base to be derived `I`-complete. This leaf module restates the clause over the
uncompleted base of the print: the prism used is the one *constructed* from the uncompleted
`AllOrders.Normalized G` by `Masullo.ADIV.CompletionBridge.completedGlobalPrism`, and the base of
the comparison is identified with the printed `LΛ_(p,I) A` by the proved tie `completedBase_adic`
below (no identification is assumed as a hypothesis).
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Uncompleted

open CategoryTheory HomologicalComplex HodgeTateCup HodgeTateForms CompletionBridge
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Bridge

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)

/-! ### The completed prism of the uncompleted base -/

/-- Paper: Complete Theorem II.3.8.3.1, p. 209 (setup), with Definitions II.1.2.1.1–2, p. 140.
The prism `Â` of `CompletionBridge` is a joint completion of the uncompleted normalized prism `G`
of all orders: its ideal is `IÂ`, its Adams operations extend those of `A` and its orientation is
the image of the generators `d_p`. -/
@[expose] def jointOfBridge : CompletedSupplements.JointCompletion N where
  prism := completedGlobalPrism N
  normalization := completedNormalization N
  ideal_eq := by rfl
  adams n hn a := by
    have h := completed_psi_of N n hn a
    rwa [(completedSpecial N).coe_adamsRingHom, G.psi_apply] at h
  orders p := by rfl

/-- The joint completion of `jointOfBridge` is the prism of `CompletionBridge`. -/
theorem jointOfBridge_prism : (jointOfBridge N).prism = completedGlobalPrism N := by rfl

/-- The normalization of `jointOfBridge` is that of `CompletionBridge`. -/
theorem jointOfBridge_normalization :
    (jointOfBridge N).normalization = completedNormalization N := by rfl

/-- Paper: Complete Theorem II.3.8.3.1, p. 209, with Equation (II.3.7.1.1), p. 200 (the printed
object). The base of the comparison is the printed one: the completed base `B` of the prism built
from `N` is the `(p,I)`-adic completion `LΛ_(p,I) A` of the *uncompleted* base `A`, compatibly with
the maps from `A`. -/
theorem completedBase_adic (p : Nat.Primes) :
    ∃ e : CompletedBase (completedGlobalPrism N) p ≃+*
        AdicCompletion (Ideal.span {(p.val : A)} ⊔ G.I) A,
      ∀ a : A, e (algebraMap (AdicCompletion G.I A)
          (CompletedBase (completedGlobalPrism N) p) (algebraMap A (AdicCompletion G.I A) a)) =
        algebraMap A (AdicCompletion (Ideal.span {(p.val : A)} ⊔ G.I) A) a := by
  obtain ⟨e, he, -⟩ := CompletedSupplements.jointCompletion_base (jointOfBridge N) p
  exact ⟨e, he⟩

/-- Paper: Complete Theorem II.3.8.3.1, p. 209 (setup), with Theorem II.3.4.1.3, p. 182.
Completion does not change the special fibre: the schemes and algebras over `A₀ = A/I` of the print
are those over the special fibre of the completed prism. -/
def specialFibreEquiv : A ⧸ G.I ≃+* AdicCompletion G.I A ⧸ (completedGlobalPrism N).I :=
  (completedSpecialFibreEquiv N).symm

/-- The special-fibre identification is inverse to the map induced by `A → Â`. -/
theorem specialFibreEquiv_symm_mk (x : AdicCompletion G.I A) :
    (specialFibreEquiv N).symm (Ideal.Quotient.mk _ x) = AdicCompletion.evalOneₐ G.I x :=
  completedSpecialFibreEquiv_mk N x

/-- The special-fibre identification sends the class of `a ∈ A` to its class modulo `I`. -/
theorem specialFibreEquiv_symm_of (a : A) :
    (specialFibreEquiv N).symm (Ideal.Quotient.mk _ (algebraMap A (AdicCompletion G.I A) a)) =
      Ideal.Quotient.mk G.I a :=
  completedSpecialFibreEquiv_of N a

/-- Paper: Complete Theorem II.3.8.3.1, p. 209 (setup). An algebra over the special fibre `A₀ = A/I`
of the uncompleted base is an algebra over the special fibre of the completed prism, through
`specialFibreEquiv`. This is the transport used to read a smooth `A₀`-algebra of the print as a
chart of the comparison. -/
@[expose, instance_reducible] def residueAlgebra (R : Type u) [CommRing R] [Algebra (A ⧸ G.I) R] :
    Algebra (AdicCompletion G.I A ⧸ (completedGlobalPrism N).I) R :=
  ((algebraMap (A ⧸ G.I) R).comp (completedSpecialFibreEquiv N).toRingHom).toAlgebra

/-- The scalars of `residueAlgebra` are those of `A₀` through the special-fibre identification. -/
theorem residueAlgebra_algebraMap (R : Type u) [CommRing R] [Algebra (A ⧸ G.I) R]
    (x : AdicCompletion G.I A ⧸ (completedGlobalPrism N).I) :
    @algebraMap (AdicCompletion G.I A ⧸ (completedGlobalPrism N).I) R _ _
        (residueAlgebra N R) x =
      algebraMap (A ⧸ G.I) R (completedSpecialFibreEquiv N x) := by rfl

end Bridge

/-! ### The Hodge–Tate comparison over the uncompleted base

Throughout: `G` is a global prism of all orders over the uncompleted base `A` with normalization
`N`, `p` is any prime, `R` is a chart of the special fibre, and `D` is any Adams-diagonal marked
diagram resolving it. The completed base `B`, the ideal `J = J_p B`, the fibre `C = B/J`, the Adams
pullback `Y`, the conormal line `J/J²` and its dual are those of the print, built from the prism
`Â` of `CompletionBridge`, whose completed base is the printed `LΛ_(p,I) A` by `completedBase_adic`.
-/

section Clause

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
    {R : Type u} [CommRing R]
    [Algebra (AdicCompletion G.I A ⧸ (completedGlobalPrism N).I) R]
    {V : Chart (completedGlobalPrism N) R} {p : Nat.Primes}
    (D : MarkedDiagram (completedNormalization N) V p)

local notation "A₀" => AdicCompletion G.I A ⧸ GlobalPrism.I (completedGlobalPrism N)
local notation "B" => CompletedBase (completedGlobalPrism N) p
local notation "J" =>
  Ideal.map (algebraMap (AdicCompletion G.I A) (CompletedBase (completedGlobalPrism N) p))
    (GlobalPrism.J (completedGlobalPrism N) p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback (completedGlobalPrism N) R p
local notation "E" => D.algebras ⋙ cartierFibre J
local notation "r" => pullbackCoordinate (completedGlobalPrism N) R p
local notation "P" => Ideal.span {(p.val : C)}
local notation "Ω" => KaehlerDifferential A₀ R
local notation "W" n:arg => AdicCompletion P (C ⊗[A₀] (⋀[R]^n Ω))
local notation "dual" => Module.Dual C (Ideal.Cotangent J)

/-- Paper: Complete Theorem II.3.8.3.1, p. 209 (the canonicity clause), over the printed base.
The Hodge–Tate comparison of §II.3.8.3 is canonical: on the twisted completed form
`t dx₁ ∧ ⋯ ∧ dxₙ ⊗ λ₁ ⊗ ⋯ ⊗ λₙ` its value is the product of the Bocksteins `β(x₁) ⋯ β(xₙ)` of the
functions, multiplied by the function `t`, with each dual factor `λᵢ` contracted against the class
of the normalized generator `d_p` in `J/J²`. This holds in every degree `n`, for every prime `p`,
for every chart `V` of the special fibre and every Adams-diagonal resolution `D` of it, over a
global prism of all orders on an *uncompleted* base. -/
theorem comparison_bockstein_products (hD : D.IsAdamsDiagonal) (n : ℕ) (t : R) (v : Fin n → R)
    (l : Fin n → dual) :
    letI : Algebra A₀ C := (completedResidue (completedGlobalPrism N) p).toAlgebra
    (diagonalFibreHomologyIso D n).hom (HodgeTateCup.comparison D hD n
      (AdicCompletion.of P _ (1 ⊗ₜ[A₀]
        (t • exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A₀ R (v i)))) ⊗ₜ[C]
          dualTensor (completedGlobalPrism N) p n l)) =
      (∏ i, l i ((J).toCotangent (generator (completedNormalization N) p))) •
        markedAction D n (r t) (products E (structureMap D 1) n (fun i => beta D (r (v i)))) :=
  HodgeTateCup.comparison_symbol D hD n t v l

/-- Paper: Complete Theorem II.3.8.3.1, p. 209 (the canonicity clause in degree one).
In degree one the comparison is the printed map `df ↦ β(f)`: in the normalized dual basis the
twisted one-form `t df` goes to `t · β(f)`, the Bockstein of `f` of the extension
`0 → J/J² → B/J² → C → 0`. -/
theorem comparison_differential (hD : D.IsAdamsDiagonal) (t : R) (f : R) :
    letI : Algebra A₀ C := (completedResidue (completedGlobalPrism N) p).toAlgebra
    (diagonalFibreHomologyIso D 1).hom (HodgeTateCup.comparison D hD 1
      (AdicCompletion.of P _ (1 ⊗ₜ[A₀]
        (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D A₀ R f))) ⊗ₜ[C]
          (contractPower (completedNormalization N) p 1).symm 1)) =
      markedAction D 1 (r t) (beta D (r f)) := by
  let := (completedResidue (completedGlobalPrism N) p).toAlgebra
  rw [HodgeTateCup.comparison_one, contractPower_one]
  exact HodgeTateForms.comparison_symbol D t f

/-- Paper: Complete Theorem II.3.8.3.1, p. 209 (the Bockstein of the printed proof).
The Bockstein of the extension `0 → J/J² → B/J² → C → 0` takes a function to its Bockstein class
tensored with the class of the normalized generator, that is it lands in `ℋ¹ ⊗_C L_J` as printed. -/
theorem conormalBockstein (x : Y) :
    conormalBeta D x =
      beta D x ⊗ₜ[C] (J).toCotangent (generator (completedNormalization N) p) :=
  conormalBeta_apply D x

/-- Paper: Complete Theorem II.3.8.3.1, p. 209 (non-degeneracy of the contraction).
The contraction factor of the canonicity clause is not forced to vanish: the normalized dual basis
vector of the conormal line takes the value `1` on the class of the generator `d_p`, so for
`λᵢ` the normalized dual factors the formula reads `t dx₁ ∧ ⋯ ∧ dxₙ ↦ t · β(x₁) ⋯ β(xₙ)`. -/
theorem exists_dual_one :
    ∃ l : dual, l ((J).toCotangent (generator (completedNormalization N) p)) = 1 := by
  refine ⟨(conormal (completedNormalization N) p).symm.toLinearMap, ?_⟩
  rw [← conormal_one]
  exact (conormal (completedNormalization N) p).symm_apply_apply 1

end Clause

/-! ### Non-vacuity of the hypotheses

The data of the canonicity clause exist over an honestly uncompleted base: over `ℤ` with the
binomial λ-structure of all orders (Witnesses, §II.1.2.1) the affine line carries a chart and an
Adams-diagonal resolution, for every prime. -/

section Witness

/-- Paper: Complete Theorem II.3.8.3.1, p. 209 (non-vacuity), with the integral witness of
§II.1.2.1, p. 140. For every prime there is a chart of the affine line over the special fibre of
the integral prism of all orders, with a single generator, together with an Adams-diagonal marked
diagram resolving it: the hypotheses of `comparison_bockstein_products` are jointly satisfiable
with an uncompleted base. -/
theorem exists_chart_adamsDiagonal (p : Nat.Primes) :
    ∃ (V : Chart (completedGlobalPrism AllOrders.intNormalized)
        (Polynomial (AdicCompletion AllOrders.intPrism.I ℤ ⧸
          GlobalPrism.I (completedGlobalPrism AllOrders.intNormalized))))
      (D : MarkedDiagram (completedNormalization AllOrders.intNormalized) V p),
      D.IsAdamsDiagonal ∧ V.generators = {Polynomial.X} := by
  have hs : Algebra.Smooth
      (AdicCompletion AllOrders.intPrism.I ℤ ⧸
        GlobalPrism.I (completedGlobalPrism AllOrders.intNormalized))
      (Polynomial (AdicCompletion AllOrders.intPrism.I ℤ ⧸
        GlobalPrism.I (completedGlobalPrism AllOrders.intNormalized))) :=
    Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv _ Unit)
  have hadj := Polynomial.adjoin_X (R := AdicCompletion AllOrders.intPrism.I ℤ ⧸
    GlobalPrism.I (completedGlobalPrism AllOrders.intNormalized))
  obtain ⟨V, hV⟩ := chart_exists (completedNormalization AllOrders.intNormalized) hs
    {Polynomial.X} (by simpa only [Finset.coe_singleton] using hadj)
  obtain ⟨-, D, -, hD⟩ := resolutions_exist (completedNormalization AllOrders.intNormalized) V p
  exact ⟨V, D, hD, hV⟩

end Witness

/-! ### The same formula on the diagram of charts

The printed comparison (II.3.8.3.1) is a map of cohomology *sheaves* on `Y_ét`. In Lean the
presheaf-level comparison on a diagram of smooth affine algebras is
`HodgeTateCup.comparisonIso`, whose sheafification on the small étale site of `X` is
`HodgeTateCup.etaleComparison`. The statement below is the canonicity clause component by component
on that diagram, hence on every affine étale open of the site, again over an uncompleted base. -/

section Site

universe v w

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
    {p : Nat.Primes} {S : Type v} [Category.{w} S]
    (Rd : Sᵒᵖ ⥤ CommAlgCat.{u} (AdicCompletion G.I A ⧸ GlobalPrism.I (completedGlobalPrism N)))
    (M : ∀ U, HodgeTateCup.Presentation (completedNormalization N) p (Rd.obj U))

local notation "A₀" => AdicCompletion G.I A ⧸ GlobalPrism.I (completedGlobalPrism N)
local notation "B" => CompletedBase (completedGlobalPrism N) p
local notation "J" =>
  Ideal.map (algebraMap (AdicCompletion G.I A) (CompletedBase (completedGlobalPrism N) p))
    (GlobalPrism.J (completedGlobalPrism N) p)
local notation "C" => B ⧸ J
local notation "P" => Ideal.span {(p.val : C)}
local notation "dual" => Module.Dual C (Ideal.Cotangent J)

/-- Paper: Complete Theorem II.3.8.3.1, p. 209 (the canonicity clause on the diagram of charts).
Every component of the presheaf-level Hodge–Tate comparison is given by the printed formula: on
`t dx₁ ∧ ⋯ ∧ dxₙ` tensored with dual conormal factors it is the product of the Bocksteins of the
functions, multiplied by `t`, with each dual factor contracted against the class of `d_p`. The
sheafification of this comparison on the small étale site is `HodgeTateCup.etaleComparison`, so
this is the canonicity of the printed comparison of cohomology sheaves, evaluated on each affine
étale open.

The component at `U` is the presentation comparison by `HodgeTateCup.comparisonIso_hom_app`.
Its underlying map is `HodgeTateCup.comparison` for the chosen resolution followed by
`diagonalFibreHomologyIso`, by `HodgeTateCup.Presentation.iso_hom`. -/
theorem comparisonIso_app_symbol (U : Sᵒᵖ) (n : ℕ) (t : Rd.obj U) (v : Fin n → Rd.obj U)
    (l : Fin n → dual) :
    letI : Algebra A₀ C := (completedResidue (completedGlobalPrism N) p).toAlgebra
    ((HodgeTateCup.comparisonIso Rd M n).hom.app U).hom
        (AdicCompletion.of P _ (1 ⊗ₜ[A₀] (t • exteriorPower.ιMulti (Rd.obj U) n
          (fun i => KaehlerDifferential.D A₀ (Rd.obj U) (v i)))) ⊗ₜ[C]
            dualTensor (completedGlobalPrism N) p n l) =
      (∏ i, l i ((J).toCotangent (generator (completedNormalization N) p))) •
        markedAction (M U).D n
          (pullbackCoordinate (completedGlobalPrism N) (Rd.obj U) p t)
          (products ((M U).D.algebras ⋙ cartierFibre J) (structureMap (M U).D 1) n
            (fun i => beta (M U).D
              (pullbackCoordinate (completedGlobalPrism N) (Rd.obj U) p (v i)))) := by
  let := (completedResidue (completedGlobalPrism N) p).toAlgebra
  rw [HodgeTateCup.comparisonIso_hom_app, HodgeTateCup.Presentation.iso_hom]
  exact comparison_bockstein_products (M U).D (M U).hD n t v l

end Site

end Masullo.ADIV.PrimeComparison.Uncompleted
