module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_SingletonTest
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostTrace_BaseChange

/-!
# A test using almost finite projectivity

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Besides the actual tensor comparison one can use almost finite projectivity and almost faithful flatness in place of explicit functionals.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

variable {D : Type 1} [Category.{0} D] {U : D} (E : PreZeroHypercover.{1} U)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]

open PiTensorProduct
open scoped TensorProduct

variable (F : Dᵒᵖ ⥤ CommRingCat.{1}) {S : Type 1} [CommRing S] [Algebra (F.obj (op U)) S]

local notation "R" => F.obj (op U)
local notation "P" => additivePresheaf F
local notation "A" => fun n : ℕ => ⨂[R] _ : Fin n, S

variable (B : CoverAlgebra E F S)

variable {K : Type} [CommRing K]
  (a : (Functor.const Dᵒᵖ).obj (CommRingCat.of (ULift.{1} K)) ⟶ F)
  [Subsingleton E.I₀] (i : E.I₀)

local notation "tuple" => fun n : ℕ => fun _ : Fin (n+1) => i

open TauCeti.Almost

/-- Termwise almost isomorphism for the map of tensor powers. -/
@[expose] def tensorAlmostIso : Prop :=
  (∀ t : K, ¬ IsUnit t → ∀ (n : ℕ) (z : F.obj (op (meetAt E ((tuple) n)).left)),
    ∃ x : (A) (n+1), factorMap E F B ((tuple) n) x =
      (a.app (op (meetAt E ((tuple) n)).left)).hom (ULift.up t) * z) ∧
  (∀ t : K, ¬ IsUnit t → ∀ (n : ℕ) (x : (A) (n+1)),
    factorMap E F B ((tuple) n) x = 0 → (a.app (op U)).hom (ULift.up t) • x = 0)

/-- The base scalar in the ring of sections. -/
@[expose] def scalarMap (U : D) : K →+* F.obj (op U) :=
  (a.app (op U)).hom.comp ULift.ringEquiv.symm.toRingHom

attribute [local instance] memberAlgebra

/-- Geometric inputs for a single covering arrow, on its own ring of sections. -/
@[expose] def finiteTests (J : BasicSetup K) : Prop :=
  tensorAlmostIso E F (singletonAlgebra E F i) a i ∧
  finiteFaithful (R) (F.obj (op (E.X i))) J (scalarMap F a U)

theorem finiteTests_single (J : BasicSetup K) (hx : ∀ x : K, ¬ IsUnit x → x ∈ J.ideal)
    (h : finiteTests E F a i J) : singleTests E F a i := by
  refine ⟨h.1.1, h.1.2, ?_⟩
  intro t ht
  exact functional_at_base (R) (F.obj (op (E.X i))) J (scalarMap F a U) h.2 t (hx t ht)

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
