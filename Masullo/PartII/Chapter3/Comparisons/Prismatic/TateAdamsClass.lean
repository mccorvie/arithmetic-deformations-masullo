module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsLog
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateCompletedComparison

/-!
# The integral logarithmic class on a labelled Adams chart

Complete II.3.8.1.2, p. 207. This is a linear map out of the inverse line.
The positive line occurs in the logarithm, before evaluation. Changing the
transversal presentation changes both factors of the evaluation.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.TateAdamsLog

open CategoryTheory TauCeti Prismatic TatePrismaticLog TateUniversalLog
open TateDiagonalUnits TateBoundedLine TateTwist HodgeTateCup
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.TateTransversalLift
open scoped Simplicial TensorProduct PowerSeries
attribute [local instance] instTermDelta HasDerivedCategory.standard instLogLine

universe u

section Pair

variable {B : Type u} [CommRing B] (L : ModuleCat.{u} B) [Module.Invertible B L]
  (E : Type u) [CommRing E] [Algebra B E]

private theorem pair_add (x y : linePower L (-1)) (z : E ⊗[B] L) :
    pair L (x + y) E z = pair L x E z + pair L y E z := by
  induction z using TensorProduct.inductionOn with
  | tmul t l => rw [pair_apply, pair_apply, pair_apply, TensorProduct.add_tmul, map_add, add_smul]
  | add z w hz hw => rw [map_add, map_add, map_add, hz, hw, add_add_add_comm]

private theorem pair_scale (b : B) (x : linePower L (-1)) (z : E ⊗[B] L) :
    pair L (b • x) E z = b • pair L x E z := by
  induction z using TensorProduct.inductionOn with
  | tmul t l => rw [pair_apply, pair_apply, ← TensorProduct.smul_tmul', map_smul, smul_assoc]
  | add z w hz hw => rw [map_add, map_add, hz, hw, smul_add]

variable {W : ModuleCat.{u} B} [Module.Invertible B W]

private theorem pair_change (d : L ≃ₗ[B] W) (x : linePower L (-1)) (z : E ⊗[B] L) :
    pair W (lineMap d (-1) x) E (TensorProduct.map LinearMap.id d.toLinearMap z) =
      pair L x E z := by
  induction z using TensorProduct.inductionOn with
  | tmul t l =>
    rw [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
      pair_apply, pair_apply, negOneEval_apply, negOneEval_apply, ← lineMap_step d]
    change linePowerZero W (lineMap d 0 _) • t = _
    rw [lineMap_start, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add]

end Pair

section Class

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {N : Normalization G} {p : Nat.Primes} [Fact p.val.Prime]
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
  (D : MarkedDiagram N V p) (T : V.generators)
  (L : ModuleCat.{u} (CompletedBase G p)) [Module.Invertible (CompletedBase G p) L]
  (ℓ : ∀ a : SimplexCategory, rankOneUnits (D.point a).prism →*
    Multiplicative (D.algebras.obj a ⊗[CompletedBase G p] L))

local notation "B" => CompletedBase G p
local notation "K" => Functor.obj (affineCochains B) D.algebras

/-- Paper: Complete II.3.8.1.2, p. 207. Pairing the signed logarithmic
edge with the inverse line gives an integral linear cohomology class. -/
def integralClass (hn : Natural D L ℓ) (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val) :
    linePower L (-1) →ₗ[B] (K).homology 1 where
  toFun x := (edge_class D T L x ℓ hn hD hT).choose
  map_add' x y := by
    apply (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance
    rw [map_add, (edge_class D T L (x + y) ℓ hn hD hT).choose_spec.1,
      (edge_class D T L x ℓ hn hD hT).choose_spec.1,
      (edge_class D T L y ℓ hn hD hT).choose_spec.1]
    simp only [edge, value_apply, pair_add, map_add]
  map_smul' b x := by
    apply (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance
    rw [RingHom.id_apply, map_smul, (edge_class D T L (b • x) ℓ hn hD hT).choose_spec.1,
      (edge_class D T L x ℓ hn hD hT).choose_spec.1]
    simp only [edge, value_apply, pair_scale, map_smul]

theorem integralClass_apply (hn : Natural D L ℓ) (hD : D.IsAdamsDiagonal)
    (hT : IsUnit T.val) (x : linePower L (-1)) :
    (K).homologyι 1 (integralClass D T L ℓ hn hD hT x) =
      project D.algebras 1 (edge D T L x ℓ hD hT) :=
  (edge_class D T L x ℓ hn hD hT).choose_spec.1

theorem integralClass_changed (hn : Natural D L ℓ) (hD : D.IsAdamsDiagonal)
    (hT : IsUnit T.val) (x : linePower L (-1)) (v : rankOneUnits (D.point ⦋0⦌).prism) :
    (K).homologyι 1 (integralClass D T L ℓ hn hD hT x) =
      project D.algebras 1 (value D L x ℓ ⦋1⦌ (changed D T hD hT v)).toAdd :=
  (edge_class D T L x ℓ hn hD hT).choose_spec.2 v

theorem integralClass_change (hn : Natural D L ℓ) (hD : D.IsAdamsDiagonal)
    (hT : IsUnit T.val) {W : ModuleCat.{u} B} [Module.Invertible B W] (d : L ≃ₗ[B] W)
    (m : ∀ a : SimplexCategory, rankOneUnits (D.point a).prism →*
      Multiplicative (D.algebras.obj a ⊗[B] W)) (hm : Natural D W m)
    (he : ∀ v, TensorProduct.map LinearMap.id d.toLinearMap (ℓ ⦋1⦌ v).toAdd =
      (m ⦋1⦌ v).toAdd) (x : linePower L (-1)) :
    integralClass D T W m hm hD hT (lineMap d (-1) x) = integralClass D T L ℓ hn hD hT x := by
  apply (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance
  rw [integralClass_apply, integralClass_apply, edge, edge, value_apply, value_apply,
    ← he, pair_change]

end Class

section Completed

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  (J : JointCompletion N) (p : Nat.Primes) [Fact p.val.Prime]
  {R : CommAlgCat.{u} (AdicCompletion G.I A ⧸ J.prism.I)} (M : Presentation J.normalization p R)
  (T : M.V.generators)

local notation "B" => CompletedBase J.prism p
local notation "I" => Ideal.map (toCompletedBase J.prism p) (J.prism.J p)
local notation "C" => B ⧸ I
local notation "Pₚ" => completedBP p J.normalization
local notation "K" => completedCover J p
local notation "L" => ModuleCat.of B (CompletedLine J p)
local notation "F" => frame (Cover.transversal K) (Cover.orientation K)
local notation "E" => Functor.obj (affineCochains B) M.D.algebras

local instance instClassDelta : DeltaRing p.val (Pₚ).obj.carrier⟦X⟧ := (K).delta
local instance instClassNoeth : IsNoetherianRing (Pₚ).obj.carrier⟦X⟧ := (K).noetherian
local instance instClassInvertible : Module.Invertible B L := completed_invertible J p

local instance instLogClassInvertible :
    Module.Invertible B (ModuleCat.of B (Line (K).hom (K).transversal)) := completed_invertible J p

private theorem tensor_eq (x : (K).transversal.twist) :
    tmul (K).hom (K).transversal 1 x = completedTmul J p 1 x :=
  (tmul_def (K).hom (K).transversal 1 x).trans (completedTmul_def J p 1 x).symm

/-- The actual operation for the power series presentation of the completed prism. -/
@[expose] def completedOperation (a : SimplexCategory) :
    rankOneUnits (M.D.point a).prism →* Multiplicative (M.D.algebras.obj a ⊗[B] L) :=
  operation M.D (K).hom F M.hD a

theorem completedNatural : Natural M.D L (completedOperation J p M) :=
  natural M.D (K).hom F M.hD

/-- The same lift gives both the conormal rule for the logarithm and the
specified quotient of the completed line. -/
theorem completedConormal :
    letI := (baseQuotient N p J).toAlgebra
    ∃ e : L, ConormalRule M L (completedOperation J p M) e ∧
      completedFibre N p J ((1 : C) ⊗ₜ[B] e) =
        (I).toCotangent (HodgeTateForms.generator J.normalization p) := by
  let := (baseQuotient N p J).toAlgebra
  have hd : (F).d = (K).orientation := frame_def _ _
  refine ⟨tmul (K).hom (K).transversal 1 (F).e,
    conormal (K).hom F M (by rw [hd]; exact (K).map_gen), ?_⟩
  have he := (F).lifts
  rw [hd] at he
  rw [tensor_eq]
  exact (completedFibre_one_tmul N p J _).trans (completedReduction_lift J p _ he)

/-- Paper: Complete II.3.8.1.2, p. 207. The integral degree-one logarithm
of the labelled unit with coefficients in the actual inverse twist. -/
@[expose] def completedClass (hT : IsUnit T.val) : linePower L (-1) →ₗ[B] (E).homology 1 :=
  integralClass M.D T L (completedOperation J p M) (completedNatural J p M) M.hD hT

theorem completedClass_apply (hT : IsUnit T.val) (x : linePower L (-1)) :
    (E).homologyι 1 (completedClass J p M T hT x) =
      project M.D.algebras 1 (edge M.D T L x (completedOperation J p M) M.hD hT) :=
  integralClass_apply M.D T L _ (completedNatural J p M) M.hD hT x

/-- No auxiliary frame is distinguished in the definition of the integral class. -/
theorem completedClass_frame (Y : Frame (K).transversal) (hT : IsUnit T.val) :
    integralClass M.D T L (operation M.D (K).hom Y M.hD)
      (natural M.D (K).hom Y M.hD) M.hD hT = completedClass J p M T hT := by
  apply LinearMap.ext
  intro x
  apply (ModuleCat.mono_iff_injective ((E).homologyι 1)).mp inferInstance
  refine (integralClass_apply M.D T L _ (natural M.D (K).hom Y M.hD) M.hD hT x).trans ?_
  refine Eq.trans ?_ (completedClass_apply J p M T hT x).symm
  exact congrArg (fun l => project M.D.algebras 1 (edge M.D T L x l M.hD hT))
    (operation_independent M.D (K).hom Y F M.hD)

section Change

variable {S : Type u} [CommRing S] [DeltaRing p.val S] [IsNoetherianRing S]
  {Q : Prism p.val S} {g : Q.Hom (completedBP p J.normalization).obj.prism}

/-- Change of presentation commutes with the integral logarithm paired
with the inverse twist, before passing to the quotient or taking a boundary. -/
theorem completedClass_change (k : (K).source.Hom Q) (hc : Q.IsTransversal)
    (w : g.comp k = (K).hom) (Y : Frame hc) (hT : IsUnit T.val) (x : linePower L (-1)) :
    let W := ModuleCat.of B (Line g hc)
    let d : L ≃ₗ[B] W := completedChange J p k hc w
    haveI : Module.Invertible B W := Module.Invertible.congr d
    integralClass M.D T W (operation M.D g Y M.hD) (natural M.D g Y M.hD)
      M.hD hT (lineMap d (-1) x) = completedClass J p M T hT x := by
  intro W d
  have : Module.Invertible B W := Module.Invertible.congr d
  exact integralClass_change M.D T L _ (completedNatural J p M) M.hD hT d _
    (natural M.D g Y M.hD) (operation_change M.D (K).hom F g Y k w d
      (fun x => (congrArg d (tensor_eq J p x)).trans
        (completedChange_tmul J p k hc w 1 x)) M.hD ⦋1⦌) x

end Change
end Completed

end Masullo.ADIV.PrimeComparison.TateAdamsLog
