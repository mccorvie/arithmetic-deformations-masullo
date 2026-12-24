module

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Kummer
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Continuous_Imports

/-!
# Continuous cochains of the enlarged Kummer group

Paper: Complete I.3.5.3.1, p. 102, BMS §§5, 9. Use the weak topology
on Witt vectors for continuity. The coefficient ring acts by continuous
operators, so we use the discrete topology on the scalar ring for TopRep.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Filter Topology Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b U)]

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "T" => Completed c b U
local notation "W" => WittVector q (PreTilt T q)
local notation "G" => gamma q d O

section Topology

local instance modDiscrete : TopologicalSpace (ModP T q) := ⊥
local instance modDiscreteTopology : DiscreteTopology (ModP T q) := ⟨rfl⟩
private local instance truncDiscrete (n : ℕ) : TopologicalSpace (TruncatedWittVector q n (ModP T q)) := ⊥
private local instance truncDiscreteTopology (n : ℕ) :
    DiscreteTopology (TruncatedWittVector q n (ModP T q)) := ⟨rfl⟩
local instance weak : TopologicalSpace W := weakTopology c b U

private def cut (i j : ℕ) : W →+* TruncatedWittVector q (i+1) (ModP T q) :=
  (WittVector.truncate (i+1)).comp (WittVector.map (PreTilt.coeff j))

private theorem cut_continuous (i j : ℕ) : Continuous (cut c b U i j) := by
  let a := fun x : W => fun k l => PreTilt.coeff l (x.coeff k)
  have ha : Continuous a := continuous_induced_dom
  have h : Continuous (fun x : W => fun k : Fin (i+1) => a x k j) :=
    continuous_pi fun k => (continuous_apply j).comp ((continuous_apply k.val).comp ha)
  have he : (cut c b U i j : W → _) =
      TruncatedWittVector.mk q ∘ (fun x : W => fun k : Fin (i+1) => a x k j) := by
    funext x
    apply TruncatedWittVector.ext
    intro k
    rw [cut, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff,
      Function.comp_apply, TruncatedWittVector.coeff_mk]
  rw [he]
  exact continuous_of_discreteTopology.comp h

private theorem continuous_of_cut {Y : Type} [TopologicalSpace Y] (f : Y → W)
    (h : ∀ i j, Continuous (fun y => cut c b U i j (f y))) : Continuous f := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have e : Continuous (fun y => (cut c b U i j (f y)).coeff (Fin.last i)) :=
    (show Continuous (fun x : TruncatedWittVector q (i+1) (ModP T q) =>
      x.coeff (Fin.last i)) from continuous_of_discreteTopology).comp (h i j)
  simp only [cut, RingHom.comp_apply, WittVector.coeff_truncate,
    WittVector.map_coeff, Fin.val_last] at e
  exact e

/-- The weak topology is a ring topology, by reduction to finite Witt
vectors of the discrete special fibre. -/
theorem topologicalWitt : IsTopologicalRing W where
  continuous_add := continuous_of_cut c b U _ fun i j => by
    simp only [map_add]
    exact ((cut_continuous c b U i j).comp continuous_fst).add
      ((cut_continuous c b U i j).comp continuous_snd)
  continuous_mul := continuous_of_cut c b U _ fun i j => by
    simp only [map_mul]
    exact ((cut_continuous c b U i j).comp continuous_fst).mul
      ((cut_continuous c b U i j).comp continuous_snd)
  continuous_neg := continuous_of_cut c b U _ fun i j => by
    simp only [map_neg]
    exact (cut_continuous c b U i j).neg

end Topology

section Cochains

local instance scalarTopology : TopologicalSpace W₀ := ⊥
local instance scalarDiscrete : DiscreteTopology W₀ := ⟨rfl⟩

/-- Continuous representation of the full inverse limit of the finite
Kummer groups on the Witt coefficients. -/
@[expose] def kummerRepresentation : TopRep.{0} W₀ G := by
  letI := weakTopology c b U
  let : IsTopologicalRing W := topologicalWitt c b U
  letI := (towerScalars c b U).toAlgebra
  let : ContinuousSMul W₀ W := continuousSMul_of_algebraMap _ _ continuous_of_discreteTopology
  let ρ : G → W →L[W₀] W := fun g =>
    { toFun := wittAction c b U g
      map_add' := map_add _
      map_smul' := fun r x => by
        change wittAction c b U g (towerScalars c b U r * x) =
          towerScalars c b U r * wittAction c b U g x
        rw [map_mul, towerScalars_fixed]
      cont := (continuousWitt c b U).comp (continuous_const.prodMk continuous_id) }
  refine TopRep.of (X := W) (ContRepresentation.ofMonoidHom
    { toFun := ρ
      map_one' := ?_
      map_mul' := ?_ })
  · exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun (wittAction_one c b U) x
  · intro g h
    exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun (wittAction_mul c b U g h) x

local notation "V" => kummerRepresentation c b U

theorem jointAction : Continuous (fun z : G × (V).V => (V).ρ z.1 z.2) :=
  continuousWitt c b U

/-- The continuous inhomogeneous group cochain complex in all degrees. -/
@[expose] def continuousCochains : CochainComplex (ModuleCat.{0} W₀) ℕ :=
  TopRep.continuousInhomogeneousCochains (V) (jointAction c b U)

/-- The group coboundary evaluated on each distinguished generator
is the corresponding differential operator of the Koszul model. -/
theorem coboundary_direction (x : W) (j : Fin d) :
    (show C(Fin 1 → G, (V).V) from ((continuousCochains c b U).d 0 1).hom
      (ContinuousMap.const (Fin 0 → G) (show (V).V from x))) (fun _ => direction c d j) =
      towerDiff c b U j x := by
  exact (TopRep.continuousInhomogeneousCochains_d_zero_apply (jointAction c b U)
    (ContinuousMap.const (Fin 0 → G) (show (V).V from x)) (fun _ => direction c d j)).trans
    (towerDiff_apply c b U j x).symm

end Cochains

section Homogeneous

open TopRep

variable {k H : Type} [CommRing k] [TopologicalSpace k] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] (X : TopRep.{0} k H)

/-- Evaluation of a homogeneous cochain at successive partial products. -/
private def restrictCochain (n : ℕ) :
    (homogeneousCochains X).X n →ₗ[k] C(Fin n → H, X.V) where
  toFun z := ⟨fun g => resolutionEval X (n+1) z.val (Fin.partialProd g),
    (continuous_resolutionEval X _ z.val).comp
      (continuous_pi fun i => Continuous.finPartialProd (fun j => continuous_apply j) i)⟩
  map_add' x y := by ext g; simp
  map_smul' a x := by ext g; simp

private theorem restrict_inj (n : ℕ) : Function.Injective (restrictCochain X n) := by
  intro x y e
  apply Subtype.ext
  apply resolutionEval_injective
  funext g
  let u := fun i : Fin n => (g i.castSucc)⁻¹ * g i.succ
  rw [← Fin.partialProd_left_inv g]
  exact (resolutionEval_mul_left_of_forall_ρ_eq x.property (g 0) (Fin.partialProd u)).trans
    ((congrArg (X.ρ (g 0)) (ContinuousMap.congr_fun e u)).trans
      (resolutionEval_mul_left_of_forall_ρ_eq y.property (g 0) (Fin.partialProd u)).symm)

private def restrictEquiv (h : Continuous fun z : H × X.V => X.ρ z.1 z.2) (n : ℕ) :
    (homogeneousCochains X).X n ≃ₗ[k] C(Fin n → H, X.V) :=
  LinearEquiv.ofBijective (restrictCochain X n) ⟨restrict_inj X n, fun f =>
    ⟨⟨homogenization X h n f, ρ_homogenization h n f⟩,
      ContinuousMap.ext (resolutionEval_homogenization_partialProd h n f)⟩⟩

private def cochainIso (h : Continuous fun z : H × X.V => X.ρ z.1 z.2) :
    ((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex _).obj
      (homogeneousCochains X) ≅ continuousInhomogeneousCochains X h :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (restrictEquiv X h n).toModuleIso) (by
    rintro n _ rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply ContinuousMap.ext
    intro g
    symm
    change resolutionEval X (n+2) (((homogeneousCochains X).d n (n+1)).hom z).val
        (Fin.partialProd g) = _
    rw [homogeneousCochains.d_apply]
    refine (resolutionEval_d_partialProd h z.property
      (f := restrictCochain X n z) (fun _ => rfl) g).trans ?_
    exact (continuousInhomogeneousCochainsD_apply h n (restrictCochain X n z) g).trans
      (continuousInhomogeneousCochains_d_apply h n (restrictCochain X n z) g).symm)

end Homogeneous

section Group

attribute [local instance] scalarTopology scalarDiscrete

/-- Compactness of the group of compatible root systems. -/
theorem compactGroup (r : ℕ) : CompactSpace (gamma q r O) := by
  let : ∀ n : ℕ, NeZero (q ^ n) := fun _ => ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let F := fun n : ℕ => Fin r → rootsOfUnity (q ^ n) O
  have hc : IsClosed {g : ∀ n, F n | ∀ n i, (g (n+1) i).val ^ q = (g n i).val} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro n
    apply isClosed_iInter
    intro i
    apply isClosed_eq
    · exact (continuous_subtypeVal.comp ((continuous_apply i).comp
        (continuous_apply (n+1)))).pow _
    · exact continuous_subtypeVal.comp ((continuous_apply i).comp (continuous_apply n))
  exact isCompact_iff_compactSpace.mp hc.isCompact

local instance locallyCompact (r : ℕ) : LocallyCompactSpace (gamma q r O) := by
  let := compactGroup c r
  infer_instance

local notation "V" => kummerRepresentation c b U

/-- Continuous cohomology of the Kummer group computed by the inhomogeneous
complex, with the underlying period module of each cohomology group. -/
def groupCohomologyIso (n : ℕ) :
    (continuousCochains c b U).homology n ≅
      (forget₂ (TopModuleCat W₀) (ModuleCat W₀)).obj (continuousCohomology n (V)) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (cochainIso (V) (jointAction c b U)).symm ≪≫
    ((TopRep.homogeneousCochains (V)).sc n).mapHomologyIso
      (forget₂ (TopModuleCat W₀) (ModuleCat W₀))

end Group

end Masullo.Foundations.PrismaticSite.AOmega
