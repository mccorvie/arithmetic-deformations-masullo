module

public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Coordinates
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Adic_Imports

/-!
# The p-adically complete case

Paper: BMS Lemma 7.3(ii). An adically complete module with its p-adic
topology admits the required system of discrete quotients.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Filter Ideal Topology

variable (p : ℕ) {k : Type} [CommRing k] (M : Type) [AddCommGroup M] [Module k M]
  [TopologicalSpace M] [IsAdicComplete (span {(p : k)}) M]

local notation "Ip" => (span {(p : k)})
local notation "N" n:max => ((Ip ^ (n : ℕ)) • (⊤ : Submodule k M))

private theorem reduced_topology :
    (Ip).adicModuleTopology M = ⨅ n : ℕ, TopologicalSpace.induced (N n).mkQ ⊥ := by
  let := (Ip).adicTopology
  let B : ModuleFilterBasis k M := (Ip).ringFilterBasis.moduleFilterBasis ((Ip).adic_module_basis M)
  refine TopologicalSpace.ext_nhds fun x => ?_
  have hb : (@nhds M ((Ip).adicModuleTopology M) x).HasBasis (fun _ : ℕ => True)
      (fun n => (N n).mkQ ⁻¹' {(N n).mkQ x}) := by
    have eq (n : ℕ) : (N n).mkQ ⁻¹' {(N n).mkQ x} =
        (fun y => x + y) '' (((N n) : Submodule k M) : Set M) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Submodule.mkQ_apply,
        Submodule.Quotient.eq, Set.mem_image, SetLike.mem_coe]
      exact ⟨fun h => ⟨y-x,h,by abel⟩, by rintro ⟨z,hz,rfl⟩; simpa using hz⟩
    simp_rw [eq]
    refine (B.toAddGroupFilterBasis.nhds_hasBasis x).to_hasBasis ?_ ?_
    · rintro U ⟨n,rfl⟩
      exact ⟨n,trivial,Set.Subset.rfl⟩
    · exact fun n _ => ⟨_, ⟨n,rfl⟩, Set.Subset.rfl⟩
  rw [nhds_iInf]
  have eq (n : ℕ) : @nhds M (TopologicalSpace.induced (N n).mkQ ⊥) x =
      principal ((N n).mkQ ⁻¹' {(N n).mkQ x}) := by
    let : TopologicalSpace (M ⧸ N n) := ⊥
    have : DiscreteTopology (M ⧸ N n) := ⟨rfl⟩
    rw [nhds_induced, nhds_discrete, comap_pure]
  simp_rw [eq]
  exact le_antisymm (le_iInf fun n => le_principal_iff.mpr (hb.mem_of_mem (i := n) trivial))
    (hb.ge_iff.mpr fun n _ => mem_iInf_of_mem n (mem_principal.mpr Set.Subset.rfl))

private theorem adic_limit (f : ℕ → M)
    (h : ∀ i, ∃ z, ∀ᶠ n in atTop, (N i).mkQ (f n) = z) :
    ∃ x, ∀ i, ∀ᶠ n in atTop, (N i).mkQ (f n) = (N i).mkQ x := by
  choose z hz using h
  have ex (i : ℕ) : ∃ y, (N i).mkQ y = z i := (N i).mkQ_surjective (z i)
  choose g hg using ex
  have hc {i j : ℕ} (hij : i ≤ j) : g i ≡ g j [SMOD N i] := by
    obtain ⟨n, hi, hj⟩ := ((hz i).and (hz j)).exists
    have e : g i ≡ f n [SMOD N i] := (hg i).trans hi.symm
    have e' : f n ≡ g j [SMOD N j] := hj.trans (hg j).symm
    exact e.trans (e'.mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right hij)))
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I := Ip) g hc
  refine ⟨x, fun i => ?_⟩
  filter_upwards [hz i] with n hn
  exact hn.trans ((hg i).symm.trans (hx i))

/-- The discrete quotient presentation from algebraic p-adic completeness
and the p-adic topology on the module. -/
public def adicDiscreteLimit (ht : ‹TopologicalSpace M› = (Ip).adicModuleTopology M) :
    DiscreteLimit p M where
  ι := ℕ
  Q n := M ⧸ (N n)
  cut n := (N n).mkQ.toAddMonoidHom
  torsion n := by
    refine ⟨n, fun y => ?_⟩
    obtain ⟨x,rfl⟩ := (N n).mkQ_surjective y
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      ← Nat.cast_smul_eq_nsmul k, Nat.cast_pow]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)
      Submodule.mem_top
  cont n := by
    change @Continuous M (M ⧸ N n) _ ⊥ (N n).mkQ
    rw [ht, reduced_topology, continuous_iff_le_induced]
    exact iInf_le _ n
  initial f h := by
    rw [ht, reduced_topology, continuous_iInf_rng]
    exact fun i => continuous_induced_rng.mpr (h i)
  sep h := (IsHausdorff.eq_iff_smodEq (I := Ip)).mpr h
  complete f h := adic_limit p M f h

/-- Paper: BMS Lemma 7.3(ii), with the p-adic completeness hypothesis
expressed directly in terms of the module over its coefficient ring. -/
public theorem completePadicKoszul_quasiIso [Fact p.Prime] [TopologicalSpace k] (r : ℕ)
    (X : TopRep.{0} k (Multiplicative (Fin r → ℤ_[p])))
    (h : Continuous fun z : Multiplicative (Fin r → ℤ_[p]) × X.V => X.ρ z.1 z.2)
    [IsAdicComplete (span {(p : k)}) X.V]
    (ht : (inferInstance : TopologicalSpace X.V) = (Ip).adicModuleTopology X.V) :
    QuasiIso (continuousKoszulMap (padicDirections p r) X h) :=
  padicKoszul_quasiIso p r X h (adicDiscreteLimit p (k := k) X.V ht)

end Masullo.Foundations.PrismaticSite.AOmega
