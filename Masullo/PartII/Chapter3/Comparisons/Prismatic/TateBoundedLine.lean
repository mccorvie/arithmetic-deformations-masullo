module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateBoundedLine_Presentation
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTransversalLift

/-!
# The Breuil–Kisin line of the completed bounded prism

Complete II.3.8.1.2, p. 207. We use the power series presentation of the
completed prism and evaluate the transversal line at zero. Choosing a lift
of the oriented class gives a basis. The reduction is independent of this
choice. The comparison with projective line cohomology is a separate step.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateBoundedLine

open TauCeti Prismatic CompletedSupplements TateTransversalLift
open scoped TensorProduct PowerSeries

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  (J : JointCompletion N) (p : Nat.Primes)

local notation "Pₚ" => completedBP p J.normalization
local notation "B" => CompletedBase J.prism p
local notation "K" => Ideal.map (toCompletedBase J.prism p) (J.prism.J p)
local notation "L" => completedCover J p
local notation "dₚ" => toCompletedBase J.prism p (J.normalization.d p)

local instance instPrimeBoundedLine : Fact p.val.Prime := ⟨p.property⟩
local instance instDeltaBoundedLine :
    DeltaRing p.val (Pₚ).obj.carrier⟦X⟧ := (L).delta

/-- Paper: Complete II.3.8.1.2, p. 207. The positive twist of the actual
bounded prism on B, using evaluation on its power series cover. -/
@[expose] def CompletedLine : Type u := Line (L).hom (L).transversal

instance instCompletedLineAddCommGroup : AddCommGroup (CompletedLine J p) :=
  inferInstanceAs (AddCommGroup (Line (L).hom (L).transversal))

instance instCompletedLineModule : Module B (CompletedLine J p) :=
  inferInstanceAs (Module (Pₚ).obj.carrier (Line (L).hom (L).transversal))

/-- A pure tensor in the completed prism line. -/
def completedTmul (b : B) (x : (L).transversal.twist) : CompletedLine J p :=
  tmul (L).hom (L).transversal b x

theorem completedTmul_def (b : (Pₚ).obj.carrier) (x : (L).transversal.twist) :
    letI _alg := (L).hom.toRingHom.toAlgebra
    completedTmul J p b x = b ⊗ₜ[(Pₚ).obj.carrier⟦X⟧] x :=
  tmul_def (L).hom (L).transversal b x

/-- The source generator maps to the completed normalized generator. -/
theorem completed_map_gen : (L).hom (L).orientation.gen = dₚ := (L).map_gen

theorem completed_gen_mem : dₚ ∈ K := by
  rw [← completed_map_gen J p]
  exact Ideal.map_le_iff_le_comap.mp (L).hom.map_ideal_le (L).orientation.gen_mem

/-- Paper: Complete II.3.8.1.2, p. 207. Invertibility over the completed base. -/
theorem completed_invertible : Module.Invertible B (CompletedLine J p) := by
  have := (L).noetherian
  exact invertible (L).hom (L).transversal (L).orientation

/-- Paper: Complete II.3.8.1.2, p. 207. Reduction modulo the actual ideal of
the completed bounded prism to its conormal. -/
def completedReduction :
    (CompletedLine J p ⧸ (K • (⊤ : Submodule B (CompletedLine J p)))) ≃ₗ[B ⧸ K] (K).Cotangent :=
  letI _noeth := (L).noetherian
  reduction (L).hom (L).transversal (L).orientation

/-- The same reduction is obtained from any orientation of the fixed source. -/
theorem completedReduction_eq (t : (L).source.Orientation) :
    letI _noeth := (L).noetherian
    completedReduction J p = reduction (L).hom (L).transversal t := by
  have := (L).noetherian
  exact reduction_eq (L).hom (L).transversal (L).orientation t

/-- The reduction on pure tensors uses the first projection and evaluation. -/
theorem completedReduction_tmul (b : (Pₚ).obj.carrier) (x : (L).transversal.twist) :
    completedReduction J p (Submodule.Quotient.mk (completedTmul J p b x)) =
      b • TateTransversalLine.conormalMap (L).hom.toRingHom
        (Ideal.map_le_iff_le_comap.mp (L).hom.map_ideal_le)
        (TateTransversalLine.projection (L).transversal x) := by
  have := (L).noetherian
  exact (reduction_mk (L).hom (L).transversal (L).orientation _).trans
    (toConormal_tmul (L).hom (L).transversal (L).orientation b x)

/-- Every lift of the source generator reduces to the specified target class. -/
theorem completedReduction_lift (e : (L).transversal.twist)
    (he : TateTransversalLine.projection (L).transversal e =
      (L).source.ideal.toCotangent ⟨(L).orientation.gen, (L).orientation.gen_mem⟩) :
    completedReduction J p (Submodule.Quotient.mk (completedTmul J p 1 e)) =
      (K).toCotangent ⟨dₚ, completed_gen_mem J p⟩ := by
  refine (completedReduction_tmul J p 1 e).trans ?_
  rw [one_smul, he, TateTransversalLine.conormalMap_class]
  exact congrArg (K).toCotangent (Subtype.ext (L).map_gen)

/-- Existence of a basis with the prescribed conormal class. No lift is distinguished. -/
theorem completed_basis :
    ∃ v : Module.Basis Unit B (CompletedLine J p),
      completedReduction J p (Submodule.Quotient.mk (v ())) =
        (K).toCotangent ⟨dₚ, completed_gen_mem J p⟩ := by
  have := (L).noetherian
  obtain ⟨e, he⟩ := TateTransversalLine.projection_surjective (L).transversal
    ((L).source.ideal.toCotangent ⟨(L).orientation.gen, (L).orientation.gen_mem⟩)
  obtain ⟨v, hv⟩ := exists_basis_of_lift (L).hom (L).transversal (L).orientation he
  refine ⟨v, ?_⟩
  exact (congrArg (fun z : CompletedLine J p ↦
    completedReduction J p (Submodule.Quotient.mk z)) hv).trans (completedReduction_lift J p e he)

section Zero

/-- For zero global ideal, the normalized equation already equals p before
the primewise completion. -/
theorem completed_gen_zero (h : G.I = ⊥) : dₚ = (p.val : B) := by
  have hi : J.prism.I = ⊥ := by rw [J.ideal_eq, h, Ideal.map_bot]
  have hd := J.normalization.residue p
  rw [← map_natCast (Ideal.Quotient.mk J.prism.I), Ideal.Quotient.eq, hi,
    Ideal.mem_bot, sub_eq_zero] at hd
  rw [hd, map_natCast]

/-- With zero global ideal the bounded prism has ideal (p). -/
theorem completed_ideal_zero (h : G.I = ⊥) : K = Ideal.span {(p.val : B)} := by
  exact (L).target.ideal_eq.trans (by
    rw [(L).target_gen, completed_gen_zero J p h]
    rfl)

/-- The same line has a basis reducing to the class of p in (p)/(p²). -/
theorem completed_basis_zero (h : G.I = ⊥) :
    ∃ v : Module.Basis Unit B (CompletedLine J p),
      completedReduction J p (Submodule.Quotient.mk (v ())) =
        (K).toCotangent ⟨(p.val : B), by
          rw [completed_ideal_zero J p h]
          exact Ideal.mem_span_singleton_self _⟩ := by
  obtain ⟨v, hv⟩ := completed_basis J p
  exact ⟨v, hv.trans (congrArg (K).toCotangent (Subtype.ext (completed_gen_zero J p h)))⟩

end Zero

section Change

variable {T : Type*} [CommRing T] [DeltaRing p.val T] [IsNoetherianRing T]
  {Q : Prism p.val T}

/-- Comparison with any Noetherian transversal presentation receiving a map
from the chosen power series cover over the completed prism. The source
is definitionally `CompletedLine J p`. -/
def completedChange {g : Q.Hom (Pₚ).obj.prism}
    (u : (L).source.Hom Q) (hQ : Q.IsTransversal)
    (w : g.comp u = (L).hom) :
    Line (L).hom (L).transversal ≃ₗ[(Pₚ).obj.carrier] Line g hQ :=
  letI _noeth := (L).noetherian
  changePresentation (a := (L).hom) (g := g) (L).transversal u hQ w (L).orientation

theorem completedChange_tmul {g : Q.Hom (Pₚ).obj.prism}
    (u : (L).source.Hom Q) (hQ : Q.IsTransversal)
    (w : g.comp u = (L).hom) (b : (Pₚ).obj.carrier) (x : (L).transversal.twist) :
    completedChange J p u hQ w (completedTmul J p b x) =
      tmul g hQ b (TateTransversalLine.twistMap u (L).transversal hQ x) := by
  have := (L).noetherian
  exact changePresentation_tmul (L).transversal u hQ w (L).orientation b x

theorem completedReduction_change {g : Q.Hom (Pₚ).obj.prism}
    (u : (L).source.Hom Q) (hQ : Q.IsTransversal)
    (w : g.comp u = (L).hom) (t : Q.Orientation) (z : CompletedLine J p) :
    reduction g hQ t (Submodule.Quotient.mk (completedChange J p u hQ w z)) =
      completedReduction J p (Submodule.Quotient.mk z) := by
  have := (L).noetherian
  exact reduction_changePresentation (L).transversal u hQ w (L).orientation t z

end Change

end Masullo.ADIV.PrimeComparison.TateBoundedLine
