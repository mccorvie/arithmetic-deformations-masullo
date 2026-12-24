module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Witt
import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Boundary_Imports

/-!
# The Čech differential on normalized Kummer tables

Paper: Complete I.3.5.3.1, p. 102, via BMS §9. In successive edge
coordinates deleting the first vertex changes the trivialization by the
first edge. All other faces contract adjacent edges or forget the last edge.
We apply the integral pullbacks before completion, tilt and Witt vectors.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti
open Ideal KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open Filter Topology
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
    {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
    (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "G" => gamma q d O
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "W" => WittVector q (PreTilt B q)
local notation "H" k:max => (Fin k → G)
local notation "N" k:max => PComp(q, LocallyConstant (H k) ↥P)

local notation "Aₙ" k:max => LocallyConstant (H k) ↥P

section Integral

variable {k l : ℕ}

private def actLC {T Y R D : Type} [TopologicalSpace T] [TopologicalSpace Y]
    [CommRing R] [TopologicalSpace D] (act : D → R →+* R)
    (ho : ∀ x : R, IsLocallyConstant (fun z => act z x)) (a : C(T,D)) (r : C(T,Y)) :
    LocallyConstant Y R →+* LocallyConstant T R where
  toFun f := ⟨fun g => act (a g) (f (r g)), by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [((ho (f (r g))).comp_continuous a.continuous).eventually_eq g,
      (f.isLocallyConstant.comp_continuous r.continuous).eventually_eq g] with y hy hf
    exact (congrArg (act (a y)) hf).trans hy⟩
  map_one' := LocallyConstant.ext fun g => map_one (act (a g))
  map_mul' f t := LocallyConstant.ext fun g => map_mul (act (a g)) (f (r g)) (t (r g))
  map_zero' := LocallyConstant.ext fun g => map_zero (act (a g))
  map_add' f t := LocallyConstant.ext fun g => map_add (act (a g)) (f (r g)) (t (r g))

private theorem continuousOrbit (x : P) :
    IsLocallyConstant (fun g : G => plusAction c b U g x) := by
  obtain ⟨n,h⟩ := plusAction_finite c b U x
  have : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have ht : Continuous (fun g : G => g.val n) := (continuous_apply n).comp continuous_subtypeVal
  have he := (IsLocallyConstant.iff_continuous _).mpr ht
  exact (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
    (he.eventually_eq g).mono fun y hy => h y g hy

/-- Simultaneous reparametrization of the edges and change of the initial vertex. -/
def integralReparam (a : ContinuousMap (H l) ↥G) (r : ContinuousMap (H l) (H k))
    : Aₙ k →+* Aₙ l :=
  actLC (fun g => (plusAction c b U g).toAlgHom.toRingHom) (continuousOrbit c b U) a r

theorem integralReparam_apply (a : ContinuousMap (H l) ↥G) (r : ContinuousMap (H l) (H k))
    (x : Aₙ k) (g : H l) :
    integralReparam c b U a r x g = plusAction c b U (a g) (x (r g)) := by rfl

/-- Contract two adjacent edges or forget the last edge. -/
def contractEdges {T : Type} [TopologicalSpace T] [Mul T] [ContinuousMul T]
    {n : ℕ} (j : Fin (n+1)) : C(Fin (n+1) → T, Fin n → T) :=
  ⟨Fin.contractNth j (· * ·), continuous_id.finContractNth continuous_mul j⟩

theorem contractEdges_apply {T : Type} [TopologicalSpace T] [Mul T] [ContinuousMul T]
    {n : ℕ} (j : Fin (n+1)) (g : Fin (n+1) → T) :
    contractEdges j g = Fin.contractNth j (· * ·) g := by rfl

/-- Extension of the pullback to the completed integral rings. -/
@[expose] def completedReparam (a : ContinuousMap (H l) ↥G) (r : ContinuousMap (H l) (H k))
    : N k →+* N l :=
  (KummerTorus.extend (R := ℤ) q (integralReparam c b U a r).toIntAlgHom).toRingHom

private theorem completedReparam_of (a : ContinuousMap (H l) ↥G) (r : ContinuousMap (H l) (H k))
    (f : Aₙ k) :
    completedReparam c b U a r (algebraMap (Aₙ k) (N k) f) =
      algebraMap (Aₙ l) (N l) (integralReparam c b U a r f) :=
  KummerTorus.extend_of (R := ℤ) q (integralReparam c b U a r).toIntAlgHom f

private theorem reparamMod (a : ContinuousMap (H l) ↥G) (r : ContinuousMap (H l) (H k))
    (x : ModP (N k) q) (g : H l) :
    completedFunctionsMod q (H l) ↥P (ModP.map q (completedReparam c b U a r) x) g =
      ModP.map q (completedAction c b U (a g)).toAlgHom.toRingHom
        (completedFunctionsMod q (H k) ↥P x (r g)) := by
  obtain ⟨f,rfl⟩ := completionMod_surj q (Aₙ k) x
  rw [ModP.map_mk, completedReparam_of, completedFunctionsMod_of, completedFunctionsMod_of]
  refine Eq.trans ?_ (ModP.map_mk q (completedAction c b U (a g)).toAlgHom.toRingHom
    (algebraMap ↥P PComp(q, ↥P) (f (r g)))).symm
  apply congrArg (Ideal.Quotient.mk _)
  have h := completedAction_finish c b U (a g) (f (r g))
  rw [finish_def] at h
  exact h.symm

end Integral

variable [hn : Fact ¬IsUnit (p.val : Completed c b U)]

attribute [local instance] nerve_nonunit
local instance weakBoundary : TopologicalSpace W := weakTopology c b U
local instance ringBoundary : IsTopologicalRing W := topologicalWitt c b U
local notation "L" k:max => WittVector q (PreTilt (N k) q)

section Faces

variable {k l : ℕ}

/-- The Witt map is induced by the actual homomorphism of completed rings. -/
@[expose] def wittReparam (a : ContinuousMap (H l) ↥G) (r : ContinuousMap (H l) (H k))
    : L k →+* L l :=
  WittVector.map (PreTilt.map q (completedReparam c b U a r))

theorem wittReparam_apply (a : ContinuousMap (H l) ↥G) (r : ContinuousMap (H l) (H k))
    (x : L k) (g : H l) :
    nerveWittEquiv c b U l (wittReparam c b U a r x) g =
      wittAction c b U (a g) (nerveWittEquiv c b U k x (r g)) := by
  refine WittVector.ext fun i => PreTilt.ext fun j => ?_
  rw [nerveWittEquiv_coeff, wittAction_coeff, nerveWittEquiv_coeff]
  delta wittReparam
  rw [WittVector.map_coeff, PreTilt.coeff_map]
  exact reparamMod c b U a r _ _

/-- Pullback along omission of vertex zero. -/
@[expose] def firstFace (n : ℕ) : L n →+* L (n+1) :=
  wittReparam c b U (k := n) (l := n+1) ⟨fun g => g 0, continuous_apply _⟩ ⟨Fin.tail, by fun_prop⟩

/-- Pullback along omission of vertex j+1, including the last vertex. -/
@[expose] def laterFace {n : ℕ} (j : Fin (n+1)) : L n →+* L (n+1) :=
  wittReparam c b U (k := n) (l := n+1) (ContinuousMap.const _ 1)
    (contractEdges j)

theorem firstFace_apply {n : ℕ} (x : L n) (g : H (n+1)) :
    nerveWittEquiv c b U (n+1) (firstFace c b U n x) g =
      wittAction c b U (g 0) (nerveWittEquiv c b U n x (Fin.tail g)) := by
  delta firstFace
  rw [wittReparam_apply]
  rfl

theorem laterFace_apply {n : ℕ} (j : Fin (n+1)) (x : L n) (g : H (n+1)) :
    nerveWittEquiv c b U (n+1) (laterFace c b U j x) g =
      nerveWittEquiv c b U n x (Fin.contractNth j (· * ·) g) := by
  delta laterFace
  rw [wittReparam_apply, ContinuousMap.const_apply, wittAction_one, contractEdges_apply]
  rfl

/-- Alternating sum of pullbacks on the normalized, completed Witt tables. -/
@[expose] def nerveBoundary (n : ℕ) (x : L n) : L (n+1) :=
  firstFace c b U n x + ∑ j : Fin (n+1), (-1 : ℤ) ^ (j.val+1) • laterFace c b U j x

local instance boundaryScalars : TopologicalSpace (WittVector q (PreTilt O q)) := ⊥
local notation "V" => kummerRepresentation c b U

/-- Paper: Complete I.3.5.3.1, p. 102. The alternating face differential
agrees in every degree with the differential of continuous cochains. -/
theorem nerveBoundary_apply (n : ℕ) (x : L n) (g : H (n+1)) :
    nerveWittEquiv c b U (n+1) (nerveBoundary c b U n x) g =
      (show C(H (n+1), (V).V) from ((continuousCochains c b U).d n (n+1)).hom
        (nerveWittEquiv c b U n x)) g := by
  refine Eq.trans ?_ (TopRep.continuousInhomogeneousCochains_d_apply
    (jointAction c b U) n (nerveWittEquiv c b U n x) g).symm
  delta nerveBoundary
  simp only [map_add, map_sum, map_zsmul, add_apply,
    sum_apply, smul_apply, firstFace_apply, laterFace_apply]
  rfl

end Faces

end Masullo.Foundations.PrismaticSite.AOmega
