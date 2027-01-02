module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Coordinates
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedKoszul_Topology_Imports

/-!
# The weak Witt topology on the localized Kummer limit

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 7.3(ii). The topology on the Witt vectors of a
tilt is the weak topology: it is induced from the discrete topology on the reductions modulo `p`, by
the components of the tilt of each Witt coordinate. It is not the `p`-adic topology. For the weak
topology the Witt vectors are the limit of discrete groups killed by powers of `p`, and an action is
jointly continuous if every element of the reduction modulo `p` has an open stabilizer. No
assumption on the ring is made. In particular it can be zero.

The file `PrismaticAOmega_LocalizedKoszul_Action` applies this to the values of `𝔸_inf` of the
localized Kummer limit on all principal opens. The stabilizers are open because modulo `p` every
element comes from a finite level.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory Opposite Filter Topology Ideal KummerTorus EtaleKummerTower
open Masullo.ADI.Scholze AOmega AOmega.FormalLeg
open scoped TensorProduct NormedField Valued

section Weak

variable (p : ℕ) [hp : Fact p.Prime] (T : Type) [CommRing T]

local notation "W" => WittVector p (SpecialTilt p T)
local notation "Tr" n:max => TruncatedWittVector p (n + 1) (ModP T p)

/-- Paper: BMS Lemma 7.3(ii). The weak topology on the Witt vectors of the tilt. It is specified by
the components modulo `p` of each Witt coordinate, with the discrete topology on `T/p`. -/
@[expose, instance_reducible] def tiltWeakTopology : TopologicalSpace W :=
  letI : TopologicalSpace (ModP T p) := ⊥
  TopologicalSpace.induced (fun x : W => fun i j => tiltCoeff j (x.coeff i)) inferInstance

local instance modBot : TopologicalSpace (ModP T p) := ⊥
local instance modBotDiscrete : DiscreteTopology (ModP T p) := ⟨rfl⟩
local instance weakTilt : TopologicalSpace W := tiltWeakTopology p T
local instance truncBot (n : ℕ) : TopologicalSpace (Tr n) := ⊥
local instance truncBotDiscrete (n : ℕ) : DiscreteTopology (Tr n) := ⟨rfl⟩

private def tiltCut (i j : ℕ) : W →+* Tr i :=
  (WittVector.truncate (i + 1)).comp (WittVector.map (tiltCoeff j))

private theorem tiltCut_coeff (i j : ℕ) (x : W) (k : Fin (i + 1)) :
    (tiltCut p T i j x).coeff k = tiltCoeff j (x.coeff k.val) := by
  rw [tiltCut, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]

private theorem tiltCut_continuous (i j : ℕ) : Continuous (tiltCut p T i j) := by
  let a := fun x : W => fun k l => tiltCoeff l (x.coeff k)
  have ha : Continuous a := continuous_induced_dom
  have h : Continuous (fun x : W => fun k : Fin (i + 1) => a x k j) :=
    continuous_pi fun k => (continuous_apply j).comp ((continuous_apply k.val).comp ha)
  have he : (tiltCut p T i j : W → _) =
      TruncatedWittVector.mk p ∘ (fun x : W => fun k : Fin (i + 1) => a x k j) := by
    funext x
    apply TruncatedWittVector.ext
    intro k
    rw [tiltCut_coeff, Function.comp_apply, TruncatedWittVector.coeff_mk]
  rw [he]
  exact continuous_of_discreteTopology.comp h

private theorem tiltCut_initial {Y : Type} [TopologicalSpace Y] (f : Y → W)
    (h : ∀ i j, Continuous (fun y => tiltCut p T i j (f y))) : Continuous f := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have e : Continuous (fun y => (tiltCut p T i j (f y)).coeff (Fin.last i)) :=
    (show Continuous (fun x : Tr i => x.coeff (Fin.last i)) from
      continuous_of_discreteTopology).comp (h i j)
  simp only [tiltCut_coeff, Fin.val_last] at e
  exact e

private theorem tiltCut_complete (f : ℕ → W)
    (h : ∀ i j, ∃ z, ∀ᶠ n in atTop, tiltCut p T i j (f n) = z) :
    ∃ x, ∀ i j, ∀ᶠ n in atTop, tiltCut p T i j (f n) = tiltCut p T i j x := by
  have ev (i j : ℕ) : ∃ z, ∀ᶠ n in atTop, tiltCoeff j ((f n).coeff i) = z := by
    obtain ⟨z, hz⟩ := h i j
    refine ⟨z.coeff (Fin.last i), hz.mono fun n hn => ?_⟩
    rw [← hn, tiltCut_coeff, Fin.val_last]
  choose z hz using ev
  have comp (i j : ℕ) : z i (j + 1) ^ p = z i j := by
    obtain ⟨n, h₁, h₂⟩ := ((hz i (j + 1)).and (hz i j)).exists
    rw [← h₁, ← h₂, tiltCoeff_pow]
  refine ⟨WittVector.mk p fun i => tiltMk (z i) (comp i), fun i j => ?_⟩
  have hf : ∀ᶠ n in atTop, ∀ k : Fin (i + 1), tiltCoeff j ((f n).coeff k.val) = z k.val j :=
    eventually_all.mpr fun k => hz k.val j
  filter_upwards [hf] with n hn
  apply TruncatedWittVector.ext
  intro k
  rw [tiltCut_coeff, tiltCut_coeff, WittVector.coeff_mk, tiltCoeff_mk]
  exact hn k

private theorem truncated_killed (i : ℕ) (x : Tr i) : p ^ (i + 1) • x = 0 := by
  have h₀ : (p : ModP T p) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (span {(p : T)}))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)
  let u : ZMod p →+* ModP T p :=
    ZMod.castHom (ringChar.dvd h₀) (ModP T p)
  have hc : ((p ^ (i + 1) : ℕ) : Tr i) = 0 :=
    (map_natCast (TruncatedWittVector.map (i + 1) u) (p ^ (i + 1))).symm.trans
      ((congrArg _ (CharP.cast_eq_zero (TruncatedWittVector p (i + 1) (ZMod p)) _)).trans
        (map_zero _))
  rw [nsmul_eq_mul, hc, zero_mul]

/-- Paper: BMS Lemma 7.3(ii). With the weak topology, the Witt vectors of the tilt of any ring are
the limit of the discrete groups `W_i(T/p)`, which are killed by powers of `p`. -/
def tiltWeakLimit :
    letI := tiltWeakTopology p T
    DiscreteLimit p W where
  ι := ℕ × ℕ
  Q ij := Tr (Prod.fst ij)
  group _ := inferInstance
  cut ij := (tiltCut p T ij.1 ij.2).toAddMonoidHom
  torsion ij := ⟨ij.1 + 1, truncated_killed p T ij.1⟩
  cont ij := tiltCut_continuous p T ij.1 ij.2
  initial f h := tiltCut_initial p T f fun i j => h (i, j)
  sep {x y} h := by
    refine WittVector.ext fun i => tilt_ext fun j => ?_
    have e : tiltCut p T i j x = tiltCut p T i j y := h (i, j)
    have he := congrArg (fun w : Tr i => w.coeff (Fin.last i)) e
    simp only [tiltCut_coeff, Fin.val_last] at he
    exact he
  complete f h := by
    obtain ⟨x, hx⟩ := tiltCut_complete p T f fun i j => h (i, j)
    exact ⟨x, fun ij => hx ij.1 ij.2⟩

/-- The weak topology is a ring topology. -/
theorem tiltWeak_isTopologicalRing :
    letI := tiltWeakTopology p T
    IsTopologicalRing W where
  continuous_add := tiltCut_initial p T _ fun i j => by
    simp only [map_add]
    exact ((tiltCut_continuous p T i j).comp continuous_fst).add
      ((tiltCut_continuous p T i j).comp continuous_snd)
  continuous_mul := tiltCut_initial p T _ fun i j => by
    simp only [map_mul]
    exact ((tiltCut_continuous p T i j).comp continuous_fst).mul
      ((tiltCut_continuous p T i j).comp continuous_snd)
  continuous_neg := tiltCut_initial p T _ fun i j => by
    simp only [map_neg]
    exact (tiltCut_continuous p T i j).neg

variable {T} {T' : Type} [CommRing T']

/-- Maps of rings induce maps which are continuous for the weak topologies. -/
theorem tiltWeak_continuous_map (f : T →+* T') :
    letI := tiltWeakTopology p T
    letI := tiltWeakTopology p T'
    Continuous (WittVector.map (tiltMap p f) : W → WittVector p (SpecialTilt p T')) := by
  let r := fun x : W => fun i j => tiltCoeff j (x.coeff i)
  have hr : Continuous r := continuous_induced_dom
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Continuous.congr ((continuous_of_discreteTopology (f := ModP.map p f)).comp
    ((continuous_apply j).comp ((continuous_apply i).comp hr))) fun x => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, tiltCoeff_map, r]

/-- Paper: BMS Lemma 7.3(ii). A family of ring endomorphisms acts jointly continuously for the weak
topology if its action on each element of `T/p` is locally constant. -/
theorem tiltWeak_continuous_action {G : Type} [TopologicalSpace G] (φ : G → T →+* T)
    (h : ∀ (x : ModP T p) (s : G), ∀ᶠ t in 𝓝 s, ModP.map p (φ t) x = ModP.map p (φ s) x) :
    letI := tiltWeakTopology p T
    Continuous fun z : G × W => WittVector.map (tiltMap p (φ z.1)) z.2 := by
  let r := fun x : W => fun i j => tiltCoeff j (x.coeff i)
  have hr : Continuous r := continuous_induced_dom
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun j => continuous_iff_continuousAt.mpr ?_
  rintro ⟨s, x⟩
  have hd : Continuous (fun z : G × W => r z.2 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (hr.comp continuous_snd))
  have hx : ∀ᶠ z : G × W in 𝓝 (s, x), r z.2 i j = r x i j :=
    (hd.tendsto (s, x)) ((isOpen_discrete {r x i j}).mem_nhds (Set.mem_singleton _))
  have hg : ∀ᶠ z : G × W in 𝓝 (s, x), ModP.map p (φ z.1) (r x i j) =
      ModP.map p (φ s) (r x i j) := continuous_fst.tendsto (s, x) (h (r x i j) s)
  apply tendsto_const_nhds.congr'
  filter_upwards [hg, hx] with z ht hu
  simp only [Function.comp_apply, WittVector.map_coeff, tiltCoeff_map]
  exact ht.symm.trans (congrArg (ModP.map p (φ z.1)) hu.symm)

end Weak

end Masullo.Foundations.PrismaticSite.LocalizedTower
