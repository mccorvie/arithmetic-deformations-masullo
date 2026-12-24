module

public import Masullo.AppendixA.CoordinateChange.AffineChartFunctor
import Masullo.AppendixA.CoordinateChange.PullbackRestriction_Imports

/-! Complete, Appendix A.

Complete (2026-12-13) §A.3.5.1, p. 499 (TeX lines 43202–43244); ADI v1, §3.5.
Restriction of the completed Aomoto–Jackson complex along an étale map with the inherited
étale coordinates (Definition A.3.5.4), and its agreement in `D(Ŝ)` with the affine pullback
of Proposition A.3.4.19 (Lemma A.3.5.5).

The inherited coordinates on `R'` are the composite `u ∘ g`; the restriction keeps every
ordered exterior symbol `dt_M` and applies the `h`-adic completion of `u` to the coefficient.
Since forms of degree `r` are stored as functions `(Fin r ↪o Fin d) → R̂`, this is the
pointwise application of `û`. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory
open Masullo.ADII (h)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

namespace Chart
variable {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R'] {d : ℕ}

/-- Paper: Complete Definition A.3.5.4, p. 499. The target of an étale `S`-algebra map out of a
smooth `S`-algebra is smooth over `S`, so it may carry the inherited étale coordinates. -/
theorem smooth_of_etale (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) :
    Algebra.Smooth S R' := by
  have hR : (algebraMap S R).Smooth := RingHom.smooth_algebraMap.mpr g.smooth
  have hu' : u.toRingHom.Smooth := ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp hu).2
  have hc := RingHom.Smooth.comp hR hu'
  rw [show u.toRingHom.comp (algebraMap S R) = algebraMap S R' from
    RingHom.ext fun x ↦ u.commutes x] at hc
  exact RingHom.smooth_algebraMap.mp hc

/-- Paper: Complete Definition A.3.5.4, p. 499. The parameters obtained by composition are again
étale coordinates. -/
theorem etale_comp (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) :
    (u.comp g.map).toRingHom.Etale :=
  RingHom.Etale.stableUnderComposition _ _ g.etale hu

/-- Paper: Complete Definition A.3.5.4, p. 499. For an étale map `u : R → R'` the inherited
étale coordinates `u ∘ g : S[t₁,…,t_d] → R'` (same number `d` of parameters). -/
def inherit (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) : Chart S R' d where
  tower := IsScalarTower.left S
  flatBase := g.flatBase
  smooth := g.smooth_of_etale u hu
  map := u.comp g.map
  etale := g.etale_comp u hu

/-- Paper: Complete Definition A.3.5.4, p. 499. The inherited framing map is the composite `u ∘ g`. -/
theorem inherit_map (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) :
    (g.inherit u hu).map = u.comp g.map := by rfl

/-- Paper: Complete Definition A.3.5.4, p. 499. An `S`-algebra map carries `h` to `h`, hence the
`h`-adic ideal into the `h`-adic ideal. -/
theorem hIdeal_le_comap (u : R →ₐ[S] R') : hIdeal R ≤ (hIdeal R').comap u := by
  refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
  change u (algebraMap S R h) ∈ hIdeal R'
  rw [u.commutes]
  exact Ideal.subset_span rfl

/-- Paper: Complete Definition A.3.5.4, p. 499. "The coefficient map on the right is extended to
the `h`-adic completions": the map `û : R̂ → R̂'` induced by `u`. -/
def completedCoeff (u : R →ₐ[S] R') :
    AdicCompletion (hIdeal R) R →ₐ[S] AdicCompletion (hIdeal R') R' :=
  AdicCompletion.mapₐ u (hIdeal_le_comap u)

/-- Paper: Complete Definition A.3.5.4, p. 499. Characterizing equation of `completedCoeff`. -/
theorem completedCoeff_def (u : R →ₐ[S] R') :
    completedCoeff u = AdicCompletion.mapₐ u (hIdeal_le_comap u) := by rfl

/-- Paper: Complete Definition A.3.5.4, p. 499. On uncompleted coefficients `û` is `u`. -/
theorem completedCoeff_algebraMap (u : R →ₐ[S] R') (r : R) :
    completedCoeff u (algebraMap R (AdicCompletion (hIdeal R) R) r) =
      algebraMap R' (AdicCompletion (hIdeal R') R') (u r) := by
  rw [completedCoeff, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
    AdicCompletion.mapₐ_of, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]

/-- Paper: Complete Definition A.3.5.4, (A.3.5.2), p. 499. In degree `r` the restriction
`r dt_M ↦ u(r) dt_M`: the coefficient of each ordered symbol `dt_M` (`M : Fin r ↪o Fin d`)
is replaced by its image under `û`. -/
def restrictionForm (u : R →ₐ[S] R') (r : ℕ) :
    ((Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R) →ₗ[S]
      ((Fin r ↪o Fin d) → AdicCompletion (hIdeal R') R') :=
  LinearMap.pi fun M ↦ (completedCoeff u).toLinearMap ∘ₗ LinearMap.proj M

/-- Paper: Complete Definition A.3.5.4, (A.3.5.2), p. 499. Evaluation of `restrictionForm`. -/
theorem restrictionForm_apply (u : R →ₐ[S] R') (r : ℕ)
    (ω : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R) (M : Fin r ↪o Fin d) :
    restrictionForm u r ω M = completedCoeff u (ω M) := by rfl

/-- Paper: Complete Definition A.3.5.4, (A.3.5.2), p. 499. The degree-`r` term of `ρ_u` as a
morphism from the degree-`r` term of `q-Ω_{R,g}` to that of `q-Ω_{R',u∘g}`. -/
def restrictionTerm (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) (r : ℕ) :
    g.complex.X r ⟶ (g.inherit u hu).complex.X r :=
  ModuleCat.ofHom (restrictionForm u r)

/-- Paper: Complete Definition A.3.5.4, (A.3.5.2), p. 499. Characterizing equation of
`restrictionTerm`. -/
theorem restrictionTerm_apply (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale)
    (r : ℕ) (ω : g.complex.X r) (M : Fin r ↪o Fin d) :
    (g.restrictionTerm u hu r).hom ω M = completedCoeff u (ω M) := by rfl

section RestrictionHelpers

variable {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R'] {d : ℕ}

/-- Formal étaleness: two `S`-algebra maps out of `R` into a ring `D` agree if they agree on the
étale coordinates and modulo a nilpotent ideal. -/
private theorem rh_unique_lift (g : Chart S R d) {D E : Type} [CommRing D] [CommRing E]
    [Algebra S D] [Algebra S E] (p : D →ₐ[S] E) (hn : IsNilpotent (RingHom.ker p.toRingHom))
    (w w' : R →ₐ[S] D) (hp : p.comp w = p.comp w') (hg : w.comp g.map = w'.comp g.map) :
    w = w' := by
  let : Algebra P[d] R := g.map.toRingHom.toAlgebra
  let : Algebra P[d] D := (w.comp g.map).toRingHom.toAlgebra
  let : Algebra P[d] E := (p.comp (w.comp g.map)).toRingHom.toAlgebra
  let : Algebra.Etale P[d] R := g.etale.toAlgebra
  let : IsScalarTower S P[d] R := IsScalarTower.of_algHom g.map
  let : IsScalarTower S P[d] D := IsScalarTower.of_algHom (w.comp g.map)
  let p' : D →ₐ[P[d]] E := { p.toRingHom with commutes' := fun _ ↦ rfl }
  let w1 : R →ₐ[P[d]] D := { w.toRingHom with commutes' := fun _ ↦ rfl }
  let w2 : R →ₐ[P[d]] D :=
    { w'.toRingHom with commutes' := fun x ↦ (AlgHom.congr_fun hg x).symm }
  have e : w1 = w2 := Algebra.FormallyUnramified.ext' p.toRingHom hn w1 w2
    (fun x ↦ AlgHom.congr_fun hp x)
  exact AlgHom.ext fun x ↦ AlgHom.congr_fun e x

private theorem rh_factor_nilpotent (A : Type) [CommRing A] [Algebra S A] (n : ℕ) (hn : 0 < n) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.factorₐ S
      (Ideal.pow_le_self hn.ne' : hIdeal A ^ n ≤ hIdeal A)).toRingHom) := by
  use n
  change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : hIdeal A ^ n ≤ hIdeal A)) ^ n = ⊥
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
  exact Ideal.map_mk_eq_bot_of_le le_rfl

private theorem rh_factor_evalOne (A : Type) [CommRing A] [Algebra S A] {n : ℕ} (hn : 0 < n)
    (x : AdicCompletion (hIdeal A) A) :
    Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : hIdeal A ^ n ≤ hIdeal A)
      (AdicCompletion.evalₐ (hIdeal A) n x) = AdicCompletion.evalOneₐ (hIdeal A) x := by
  rw [← AdicCompletion.factorₐ_evalₐ_one, ← AdicCompletion.factor_evalₐTC hn x,
    Ideal.Quotient.factor_comp_apply]

/-- Elements of the kernel of `evalₐ n` on the completion are multiples of `h ^ n`. -/
private theorem rh_eval_ker (A : Type) [CommRing A] [Algebra S A] (n : ℕ)
    (x : AdicCompletion (hIdeal A) A) (hx : AdicCompletion.evalₐ (hIdeal A) n x = 0) :
    x ∈ (Ideal.map (algebraMap A (AdicCompletion (hIdeal A) A)) (hIdeal A)) ^ n := by
  have hI : (hIdeal A).FG := Submodule.fg_span_singleton _
  rw [← Ideal.map_pow]
  have he : (hIdeal A ^ n • ⊤ : Ideal A) = hIdeal A ^ n := by simp
  have he' : AdicCompletion.eval (hIdeal A) A n x = 0 := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval (hIdeal A) x (le_of_eq he.symm), hx, map_zero]
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval hI, Ideal.smul_top_eq_map] at he'
  exact he'

private theorem rh_map_ker (ψ : AdicCompletion (hIdeal R) R →ₐ[S] AdicCompletion (hIdeal R') R')
    (n : ℕ) (z : AdicCompletion (hIdeal R) R)
    (hz : z ∈ (Ideal.map (algebraMap R (AdicCompletion (hIdeal R) R)) (hIdeal R)) ^ n) :
    AdicCompletion.evalₐ (hIdeal R') n (ψ z) = 0 := by
  have hh : (ψ.toRingHom.comp (algebraMap R (AdicCompletion (hIdeal R) R)))
        (algebraMap S R h) = algebraMap R' (AdicCompletion (hIdeal R') R') (algebraMap S R' h) := by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply S R (AdicCompletion (hIdeal R) R),
      ← IsScalarTower.algebraMap_apply S R' (AdicCompletion (hIdeal R') R')]
    exact ψ.commutes h
  have hle : (Ideal.map (algebraMap R (AdicCompletion (hIdeal R) R)) (hIdeal R)).map
      ψ.toRingHom ≤ Ideal.map (algebraMap R' (AdicCompletion (hIdeal R') R')) (hIdeal R') := by
    rw [Ideal.map_map]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    rw [SetLike.mem_coe, Ideal.mem_comap, hh]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  have h1 := Ideal.mem_map_of_mem ψ.toRingHom hz
  rw [Ideal.map_pow] at h1
  have h2 := Ideal.pow_right_mono hle n h1
  rw [← Ideal.map_pow] at h2
  have hk : Ideal.map (algebraMap R' (AdicCompletion (hIdeal R') R')) (hIdeal R' ^ n) ≤
      RingHom.ker (AdicCompletion.evalₐ (hIdeal R') n).toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change AdicCompletion.evalₐ (hIdeal R') n (algebraMap R' (AdicCompletion (hIdeal R') R') a) = 0
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  exact hk h2

/-- Two `S`-algebra maps between completions agree if they agree modulo `h` and on the étale
coordinates. -/
private theorem rh_hom_ext (g : Chart S R d)
    (ψ₁ ψ₂ : AdicCompletion (hIdeal R) R →ₐ[S] AdicCompletion (hIdeal R') R')
    (hs : ∀ b, AdicCompletion.evalOneₐ (hIdeal R') (ψ₁ b) = AdicCompletion.evalOneₐ (hIdeal R') (ψ₂ b))
    (hc : ∀ j, ψ₁ (g.coord j) = ψ₂ (g.coord j)) : ψ₁ = ψ₂ := by
  have key : ∀ n (r : R), AdicCompletion.evalₐ (hIdeal R') n (ψ₁ (algebraMap R (AdicCompletion (hIdeal R) R) r)) =
      AdicCompletion.evalₐ (hIdeal R') n (ψ₂ (algebraMap R (AdicCompletion (hIdeal R) R) r)) := by
    intro n r
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton (R' ⧸ hIdeal R' ^ 0) := by
        rw [pow_zero, Ideal.one_eq_top]; infer_instance
      exact Subsingleton.elim _ _
    · let e : AdicCompletion (hIdeal R') R' →ₐ[S] R' ⧸ hIdeal R' ^ n :=
        (AdicCompletion.evalₐ (hIdeal R') n).restrictScalars S
      let ι : R →ₐ[S] AdicCompletion (hIdeal R) R := IsScalarTower.toAlgHom S R (AdicCompletion (hIdeal R) R)
      have hw := rh_unique_lift g (Ideal.Quotient.factorₐ S
        (Ideal.pow_le_self hn.ne' : hIdeal R' ^ n ≤ hIdeal R'))
        (rh_factor_nilpotent R' n hn) ((e.comp ψ₁).comp ι) ((e.comp ψ₂).comp ι) ?_ ?_
      · exact AlgHom.congr_fun hw r
      · refine AlgHom.ext fun x ↦ ?_
        change Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : hIdeal R' ^ n ≤ hIdeal R') (AdicCompletion.evalₐ (hIdeal R') n (ψ₁ (algebraMap R (AdicCompletion (hIdeal R) R) x))) =
          Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : hIdeal R' ^ n ≤ hIdeal R') (AdicCompletion.evalₐ (hIdeal R') n (ψ₂ (algebraMap R (AdicCompletion (hIdeal R) R) x)))
        rw [rh_factor_evalOne R' hn, rh_factor_evalOne R' hn]
        exact hs _
      · refine MvPolynomial.algHom_ext fun j ↦ ?_
        change AdicCompletion.evalₐ (hIdeal R') n (ψ₁ (algebraMap R (AdicCompletion (hIdeal R) R) (g.map (MvPolynomial.X j)))) =
          AdicCompletion.evalₐ (hIdeal R') n (ψ₂ (algebraMap R (AdicCompletion (hIdeal R) R) (g.map (MvPolynomial.X j))))
        exact congrArg _ (hc j)
  refine AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal R) n x)
  have hxy : x - algebraMap R (AdicCompletion (hIdeal R) R) y ∈ (Ideal.map (algebraMap R (AdicCompletion (hIdeal R) R))
      (hIdeal R)) ^ n := by
    refine rh_eval_ker R n _ ?_
    rw [map_sub, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, hy, sub_self]
  have p1 := rh_map_ker ψ₁ n _ hxy
  have p2 := rh_map_ker ψ₂ n _ hxy
  rw [map_sub, map_sub, sub_eq_zero] at p1 p2
  rw [p1, p2, key]

private theorem rh_evalOne_congr (ψ : AdicCompletion (hIdeal R) R →ₐ[S] AdicCompletion (hIdeal R') R')
    (x y : AdicCompletion (hIdeal R) R)
    (hxy : AdicCompletion.evalOneₐ (hIdeal R) x = AdicCompletion.evalOneₐ (hIdeal R) y) :
    AdicCompletion.evalOneₐ (hIdeal R') (ψ x) = AdicCompletion.evalOneₐ (hIdeal R') (ψ y) := by
  have hI : (hIdeal R).FG := Submodule.fg_span_singleton _
  have hmem : x - y ∈ (Ideal.map (algebraMap R (AdicCompletion (hIdeal R) R)) (hIdeal R)) ^ 1 := by
    rw [pow_one, ← AdicCompletion.ker_evalOneₐ_eq_map (hIdeal R) hI, RingHom.mem_ker]
    change AdicCompletion.evalOneₐ (hIdeal R) (x - y) = 0
    rw [map_sub, hxy, sub_self]
  have h0 := rh_map_ker ψ 1 _ hmem
  have h1 := rh_factor_evalOne R' Nat.one_pos (ψ (x - y))
  rw [h0, map_zero, map_sub, map_sub] at h1
  exact sub_eq_zero.mp h1.symm

private theorem rh_coord (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) (j : Fin d) :
    completedCoeff u (g.coord j) = (g.inherit u hu).coord j := by
  rw [Chart.coord, completedCoeff_algebraMap]
  rfl

/-- The lifted scalings commute with `û`, by formal étale uniqueness. -/
private theorem rh_scaling (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) (i : Fin d)
    (b : AdicCompletion (hIdeal R) R) :
    completedCoeff u (g.scaling i b) = (g.inherit u hu).scaling i (completedCoeff u b) := by
  have hext := rh_hom_ext g ((completedCoeff u).comp (g.scaling i).toAlgHom)
    (((g.inherit u hu).scaling i).toAlgHom.comp (completedCoeff u)) ?_ ?_
  · exact AlgHom.congr_fun hext b
  · intro b
    have e1 := rh_evalOne_congr (completedCoeff u) _ _ ((g.scaling_spec i).2.2.1 b)
    have e2 := ((g.inherit u hu).scaling_spec i).2.2.1 (completedCoeff u b)
    exact e1.trans e2.symm
  · intro j
    have e1 := (g.scaling_spec i).2.2.2 j
    have e2 := ((g.inherit u hu).scaling_spec i).2.2.2 j
    change completedCoeff u (g.scaling i (g.coord j)) =
      (g.inherit u hu).scaling i (completedCoeff u (g.coord j))
    rw [e1, rh_coord g u hu, e2]
    split_ifs
    · rw [map_mul, rh_coord g u hu]
      exact congrArg (· * _) (AlgHom.commutes (completedCoeff u) _)
    · exact rh_coord g u hu j

private theorem rh_jackson (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) (i : Fin d)
    (b : AdicCompletion (hIdeal R) R) :
    completedCoeff u (g.jackson i b) = (g.inherit u hu).jackson i (completedCoeff u b) := by
  refine ((g.inherit u hu).existsUnique_difference i (completedCoeff u b)).unique ?_
    (((g.inherit u hu).jackson_spec i (completedCoeff u b)))
  rw [← rh_scaling g u hu i b, ← map_sub, ← g.jackson_spec i b, map_mul, map_mul,
    rh_coord g u hu i]
  rw [AlgHom.commutes]

end RestrictionHelpers
/-- Paper: Complete Lemma A.3.5.5 (ADI Lemma 3.5.5), p. 499. First sentence of the proof
("It is a cochain map since the lifted scalings commute with `u` by formal étale uniqueness,
and division by `htᵢ` gives the Jackson identity"): the termwise restriction commutes with the
Aomoto–Jackson differentials of `g` and of the inherited coordinates `u ∘ g`. -/
theorem restriction_comm (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) (r : ℕ) :
    g.complex.d r (r + 1) ≫ g.restrictionTerm u hu (r + 1) =
      g.restrictionTerm u hu r ≫ (g.inherit u hu).complex.d r (r + 1) := by
  have hd : ∀ (c : Chart S R' d), c.complex.d r (r + 1) = ModuleCat.ofHom (c.differential r) :=
    fun c ↦ by simp only [Chart.complex, CochainComplex.of_d]
  have hd0 : g.complex.d r (r + 1) = ModuleCat.ofHom (g.differential r) := by
    simp only [Chart.complex, CochainComplex.of_d]
  rw [hd0, hd (g.inherit u hu)]
  refine ModuleCat.hom_ext (LinearMap.ext fun ω ↦ funext fun J ↦ ?_)
  change completedCoeff u ((g.differential r ω) J) =
    ((g.inherit u hu).differential r (restrictionForm u r ω)) J
  rw [g.differential_apply r ω J, (g.inherit u hu).differential_apply r _ J, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, rh_jackson g u hu]
  rfl

/-- Paper: Complete Definition A.3.5.4, (A.3.5.2), p. 499. The restriction in the inherited
coordinates `ρ_u : q-Ω_{R,g} → q-Ω_{R',u∘g}`, `r dt_M ↦ u(r) dt_M`, as a cochain map of
completed Aomoto–Jackson complexes over `S`. -/
def restriction (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) :
    g.complex ⟶ (g.inherit u hu).complex :=
  CochainComplex.ofHom (g.restrictionTerm u hu) (g.restriction_comm u hu)

/-- Paper: Complete Definition A.3.5.4, (A.3.5.2), p. 499. The components of `ρ_u`. -/
theorem restriction_f (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) (r : ℕ) :
    (g.restriction u hu).f r = g.restrictionTerm u hu r := by rfl

/-- Paper: Complete Definition A.3.5.4, (A.3.5.2), p. 499. `ρ_u(ω)` has coefficient `û(ω_M)` at
every ordered exterior symbol `dt_M`. -/
theorem restriction_apply (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) (r : ℕ)
    (ω : g.complex.X r) (M : Fin r ↪o Fin d) :
    ((g.restriction u hu).f r).hom ω M = completedCoeff u (ω M) := by rfl

/-- Paper: Complete Definition A.3.5.4, (A.3.5.2), p. 499. Sanity check: the restriction `ρ_u` is
nonzero in every degree `r` admitting an ordered symbol `dt_M` as soon as the completed target
is nonzero (it sends the form `1 · dt_M` to `1 · dt_M`). -/
theorem restriction_f_ne_zero (g : Chart S R d) (u : R →ₐ[S] R') (hu : u.toRingHom.Etale)
    (r : ℕ) (M : Fin r ↪o Fin d) [Nontrivial (AdicCompletion (hIdeal R') R')] :
    (g.restriction u hu).f r ≠ 0 := by
  intro h0
  let ω : g.complex.X r := fun _ ↦ (1 : AdicCompletion (hIdeal R) R)
  have key := g.restriction_apply u hu r ω M
  have h0' : ((g.restriction u hu).f r).hom = 0 := by rw [h0]; exact ModuleCat.hom_zero
  have z : ((g.restriction u hu).f r).hom ω M = 0 := by rw [h0']; rfl
  exact zero_ne_one (z.symm.trans (key.trans (map_one (completedCoeff u))))

end Chart

namespace AffineChart

section RestrictionComparisonHelpers

variable {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R'] {d : ℕ}
variable {g : Chart S R d} {u : R →ₐ[S] R'}

/-- Enlarge the target presentation so the source frame maps to the target frame and the other
source variables map to fresh variables. -/
private theorem sw340_n20_exists_aligned_lift {hu : u.toRingHom.Etale} [Nontrivial R']
    (T : FramedPresentation g) :
    ∃ (V : FramedPresentation (g.inherit u hu))
      (l : ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation u),
      ∀ i, l.vars (T.coord i) = V.coord i := by
  obtain ⟨U, -⟩ := FramedPresentation.exists_of_chart (g.inherit u hu)
  let a := fun j : Fin T.vars ↦ (U.data.onto (u (T.data.ε (MvPolynomial.X j)))).choose
  have ha (j : Fin T.vars) := (U.data.onto (u (T.data.ε (MvPolynomial.X j)))).choose_spec
  obtain ⟨_, _, V, l, _, _, _, _, hf, _, hc⟩ := T.adjoin_lift U u a ha false
  have hdisj (j : Fin T.vars) : l.vars j ∉ Set.range V.coord := by
    rintro ⟨i, hi⟩
    have hval := congrArg Fin.val hi
    rw [hc i, hf j] at hval
    change (U.coord i).val = U.vars + j.val at hval
    exact (Nat.not_lt_of_ge (hval ▸ Nat.le_add_right U.vars j.val)) (U.coord i).isLt
  let e := (Equiv.ofInjective T.coord T.coord.injective).symm
  let p : Set.range T.coord ↪ Set.range V.coord :=
    (e.toEmbedding.trans (Equiv.ofInjective V.coord V.coord.injective).toEmbedding)
  let q : {j // j ∉ Set.range T.coord} ↪ {j // j ∉ Set.range V.coord} :=
    ⟨fun j ↦ ⟨l.vars j, hdisj j⟩,
      fun _ _ hq ↦ Subtype.ext (l.vars.injective (congrArg Subtype.val hq))⟩
  let v : Fin T.vars ↪ Fin V.vars :=
    ((Equiv.sumCompl (· ∈ Set.range T.coord)).symm.toEmbedding.trans (p.sumMap q)).trans
      (Equiv.sumCompl (· ∈ Set.range V.coord)).toEmbedding
  have hv (i : Fin d) : v (T.coord i) = V.coord i := by
    simp only [v, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.sumCompl_symm_apply_of_pos (Set.mem_range_self i), Function.Embedding.coe_sumMap,
      Sum.map_inl, Equiv.sumCompl_apply_inl, p, e, Equiv.ofInjective_symm_apply]
    rfl
  refine ⟨V, ⟨v, MvPolynomial.algHom_ext fun j ↦ ?_⟩, hv⟩
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
  by_cases hj : j ∈ Set.range T.coord
  · obtain ⟨i, rfl⟩ := hj
    rw [hv]
    have hT := AlgHom.congr_fun T.extendsChart (MvPolynomial.X i)
    have hV := AlgHom.congr_fun V.extendsChart (MvPolynomial.X i)
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, Chart.inherit_map] at hT hV
    rw [hT]
    exact hV
  · have hj' : v j = l.vars j := by
      simp only [v, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        Equiv.sumCompl_symm_apply_of_neg hj, Function.Embedding.coe_sumMap,
        Sum.map_inr, Equiv.sumCompl_apply_inr]
      rfl
    rw [hj']
    simpa only [AlgHom.comp_apply, MvPolynomial.rename_X] using
      AlgHom.congr_fun l.over (MvPolynomial.X j)

private theorem sw340_n20_eval_algebraMap {A : Type} [CommRing A] (I : Ideal A)
    (n : ℕ) (a : A) :
    AdicCompletion.evalₐ I n (algebraMap A (AdicCompletion I A) a) = Ideal.Quotient.mk _ a := by
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.evalₐ_of]

private theorem sw340_n20_evalOne_map {A B : Type} [CommRing A] [Algebra S A]
    [CommRing B] [Algebra S B] {I : Ideal A} {J : Ideal B}
    (f : A →ₐ[S] B) (hf : I ≤ J.comap f)
    (x : AdicCompletion I A) (a : A)
    (ha : AdicCompletion.evalOneₐ I x = Ideal.Quotient.mk I a) :
    AdicCompletion.evalOneₐ J (AdicCompletion.mapₐ f hf x) = Ideal.Quotient.mk J (f a) := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 1 x)
  rw [← AdicCompletion.factorₐ_evalₐ_one, ← hb, Ideal.Quotient.factor_mk] at ha
  rw [← AdicCompletion.factorₐ_evalₐ_one, AdicCompletion.evalₐ_mapₐ, ← hb,
    Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
  change f b - f a ∈ J
  rw [← map_sub]
  exact hf ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 ha)

private theorem sw340_n20_reduce {A : Type} [CommRing A] [Algebra S A]
    (I : Ideal A) (hI : algebraMap S A h ∈ I)
    (f : AdicCompletion (hIdeal R) R →ₐ[S] AdicCompletion I A)
    (n : ℕ) (x : AdicCompletion (hIdeal R) R) (a : R)
    (ha : AdicCompletion.evalₐ (hIdeal R) n x = Ideal.Quotient.mk _ a) :
    AdicCompletion.evalₐ I n (f x) =
      AdicCompletion.evalₐ I n (f (algebraMap R (AdicCompletion (hIdeal R) R) a)) := by
  have hz := Chart.rh_eval_ker R n (x - algebraMap R (AdicCompletion (hIdeal R) R) a) (by
    rw [map_sub, ha, sw340_n20_eval_algebraMap, sub_self])
  have hgen : (hIdeal R).map (algebraMap R (AdicCompletion (hIdeal R) R)) =
      Ideal.span {algebraMap R (AdicCompletion (hIdeal R) R) (algebraMap S R h)} :=
    (Ideal.map_span (algebraMap R (AdicCompletion (hIdeal R) R)) {algebraMap S R h}).trans
      (congrArg Ideal.span Set.image_singleton)
  rw [hgen, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
  obtain ⟨c, hc⟩ := hz
  have hs : f (algebraMap R (AdicCompletion (hIdeal R) R) (algebraMap S R h)) =
      algebraMap S (AdicCompletion I A) h := by
    rw [← IsScalarTower.algebraMap_apply S R (AdicCompletion (hIdeal R) R), f.commutes]
  have he := ((AdicCompletion.evalₐ I n).restrictScalars S).commutes h
  change AdicCompletion.evalₐ I n (algebraMap S (AdicCompletion I A) h) =
    algebraMap S (A ⧸ I ^ n) h at he
  have hz' : (algebraMap S (A ⧸ I ^ n) h) ^ n = 0 := by
    rw [IsScalarTower.algebraMap_apply S A (A ⧸ I ^ n), Ideal.Quotient.algebraMap_eq, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hI n)
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hc, map_mul, map_mul, map_pow, hs, map_pow,
    he, hz', zero_mul]

/-- Formal étale uniqueness at each finite quotient determines the coefficient map on the
completion. -/
private theorem sw340_n20_section_ext {A : Type} [CommRing A] [Algebra S A]
    (I : Ideal A) (hI : algebraMap S A h ∈ I)
    (f₁ f₂ : AdicCompletion (hIdeal R) R →ₐ[S] AdicCompletion I A)
    (hmod : ∀ a : R, AdicCompletion.evalOneₐ I
      (f₁ (algebraMap R (AdicCompletion (hIdeal R) R) a)) =
      AdicCompletion.evalOneₐ I (f₂ (algebraMap R (AdicCompletion (hIdeal R) R) a)))
    (hcoord : ∀ i, f₁ (g.coord i) = f₂ (g.coord i)) : f₁ = f₂ := by
  refine AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  rcases n with _ | n
  · have : Subsingleton (A ⧸ I ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      infer_instance
    exact Subsingleton.elim _ _
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal R) (n+1) x)
  rw [sw340_n20_reduce I hI f₁ _ _ a ha.symm, sw340_n20_reduce I hI f₂ _ _ a ha.symm]
  let p := Ideal.Quotient.factorₐ S (Ideal.pow_le_self (Nat.succ_ne_zero n) : I ^ (n+1) ≤ I)
  have hp : IsNilpotent (RingHom.ker p.toRingHom) := by
    refine ⟨n+1, ?_⟩
    change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero n) :
      I ^ (n+1) ≤ I)) ^ (n+1) = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
    exact Ideal.map_mk_eq_bot_of_le le_rfl
  let e := (AdicCompletion.evalₐ I (n+1)).restrictScalars S
  let ι := IsScalarTower.toAlgHom S R (AdicCompletion (hIdeal R) R)
  have hfactor (y : AdicCompletion I A) : p (e y) = AdicCompletion.evalOneₐ I y := by
    change Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero n) : I ^ (n+1) ≤ I)
      (AdicCompletion.evalₐ I (n+1) y) = _
    rw [← AdicCompletion.factorₐ_evalₐ_one, ← AdicCompletion.factor_evalₐTC (Nat.succ_le_succ
      (Nat.zero_le n)) y, Ideal.Quotient.factor_comp_apply]
  have he := Chart.rh_unique_lift g p hp ((e.comp f₁).comp ι) ((e.comp f₂).comp ι)
    (AlgHom.ext fun b ↦ by
      simp only [AlgHom.comp_apply, hfactor]
      exact hmod b)
    (MvPolynomial.algHom_ext fun i ↦ congrArg e (hcoord i))
  exact AlgHom.congr_fun he a

private theorem sw340_n20_sections {hu : u.toRingHom.Etale}
    (T : FramedPresentation g) (V : FramedPresentation (g.inherit u hu))
    (l : ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation u)
    (hl : ∀ i, l.vars (T.coord i) = V.coord i)
    (b : AdicCompletion (hIdeal R) R) :
    l.ordinaryMap (T.sectionMap b) = V.sectionMap (Chart.completedCoeff u b) := by
  have hh : algebraMap S P[V.vars] h ∈ V.ordinaryIdeal :=
    (show hIdeal P[V.vars] ≤ V.ordinaryIdeal from le_sup_left) (Ideal.subset_span rfl)
  have he := sw340_n20_section_ext (g := g) V.ordinaryIdeal hh
    (l.ordinaryMap.comp T.sectionMap) (V.sectionMap.comp (Chart.completedCoeff u)) ?_ ?_
  · exact AlgHom.congr_fun he b
  · intro a
    obtain ⟨p, rfl⟩ := T.data.onto a
    simp only [AlgHom.comp_apply, Chart.completedCoeff_algebraMap, ParameterLift.ordinaryMap]
    rw [sw340_n20_evalOne_map _ l.ideal_le _ p (T.sectionMap_spec.2 p)]
    have ho := AlgHom.congr_fun l.over p
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at ho
    rw [← ho, V.sectionMap_spec.2]
  · intro i
    simp only [AlgHom.comp_apply, T.sectionMap_spec.1, Chart.rh_coord g u hu, V.sectionMap_spec.1]
    rw [ParameterLift.ordinaryMap, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
      AdicCompletion.mapₐ_of, MvPolynomial.rename_X, hl,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]

private theorem sw340_n20_wedge_permute {B : Type} [AddCommGroup B] [Module S B] {r n : ℕ}
    (v : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) (b : B) :
    wedgeForm (v ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : S) • wedgeForm v b := by
  funext K
  rw [Pi.smul_apply, wedgeForm_apply, wedgeForm_apply, ← mul_smul, ← Matrix.det_permute']
  rfl

private theorem sw340_n20_map_wedge {hu : u.toRingHom.Etale}
    (T : FramedPresentation g) (V : FramedPresentation (g.inherit u hu))
    (l : ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation u)
    {r : ℕ} (v : Fin r → Fin T.vars) (hv : Function.Injective v)
    (b : AdicCompletion T.ordinaryIdeal P[T.vars]) :
    (l.map.f r).hom (wedgeForm v b) = wedgeForm (l.vars ∘ v) (l.ordinaryMap b) := by
  have hc : (Finset.univ.image v).card = r := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let e := (Finset.univ.image v).orderIsoOfFin hc
  let π : Fin r → Fin r := fun i ↦ e.symm ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
  have hπ : Function.Injective π := fun _ _ he ↦ hv (congrArg Subtype.val (e.symm.injective he))
  let σ := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ)
  let K := (Finset.univ.image v).orderEmbOfFin hc
  have hs : v = K ∘ σ := by
    funext i
    simp only [Function.comp_apply, σ, Equiv.ofBijective_apply, π, K,
      ← Finset.coe_orderIsoOfFin_apply, e, OrderIso.apply_symm_apply]
  let f : ((Fin r ↪o Fin T.vars) → AdicCompletion T.ordinaryIdeal P[T.vars]) →ₗ[S]
      ((Fin r ↪o Fin V.vars) → AdicCompletion V.ordinaryIdeal P[V.vars]) := (l.map.f r).hom
  change f (wedgeForm v b) = _
  rw [hs, sw340_n20_wedge_permute, map_smul]
  rw [← Function.comp_assoc, sw340_n20_wedge_permute]
  apply congrArg (((Equiv.Perm.sign σ : ℤˣ) : S) • ·)
  rw [wedgeForm_orderEmb]
  exact funext fun I ↦ l.map_apply r K I b

private theorem sw340_n20_ordinary_square {hu : u.toRingHom.Etale}
    (T : FramedPresentation g) (V : FramedPresentation (g.inherit u hu))
    (l : ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation u)
    (hl : ∀ i, l.vars (T.coord i) = V.coord i) :
    T.ell ≫ l.map = g.restriction u hu ≫ V.ell := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext ?_
  have hbasis (f₁ f₂ : ((Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R) →ₗ[S]
      (V.ordinaryComplex.X r))
      (h : ∀ (J : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R),
        f₁ (fun K ↦ if K = J then b else 0) = f₂ (fun K ↦ if K = J then b else 0)) :
      f₁ = f₂ := by
    refine LinearMap.pi_ext fun J b ↦ ?_
    have hs : (Pi.single J b : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R) =
        fun K ↦ if K = J then b else 0 := funext fun K ↦ Pi.single_apply J b K
    rw [hs]
    exact h J b
  refine hbasis _ _ fun J b ↦ ?_
  let ω : g.complex.X r := fun K ↦ if K = J then b else 0
  let ω' : (g.inherit u hu).complex.X r := fun K ↦ if K = J then Chart.completedCoeff u b else 0
  have h₁ : (T.ell.f r).hom ω = wedgeForm (T.coord ∘ J) (T.sectionMap b) :=
    funext fun I ↦ T.ell_apply r J I b
  have h₂ : ((g.restriction u hu).f r).hom ω = ω' := by
    funext K
    refine (g.restriction_apply u hu r ω K).trans ?_
    change Chart.completedCoeff u (if K = J then b else 0) = if K = J then _ else 0
    split_ifs
    · rfl
    · exact map_zero _
  have h₃ : (l.vars : Fin T.vars → Fin V.vars) ∘ (T.coord ∘ J) = V.coord ∘ J :=
    funext fun _ ↦ hl _
  change (l.map.f r).hom ((T.ell.f r).hom ω) = (V.ell.f r).hom (((g.restriction u hu).f r).hom ω)
  rw [h₁, h₂, sw340_n20_map_wedge T V l _ (T.coord.injective.comp J.injective),
    sw340_n20_sections T V l hl, h₃]
  exact (funext fun I ↦ V.ell_apply r J I (Chart.completedCoeff u b)).symm

private theorem sw340_n20_cancel_comparison {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B E : C} (f : A ⟶ E) (r : A ⟶ B) (j : B ⟶ E)
    [IsIso (F.map j)] (hf : f = r ≫ j) :
    F.map f ≫ inv (F.map j) = F.map r := by
  rw [hf, Functor.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem sw340_n20_pullback {hu : u.toRingHom.Etale}
    (T : FramedPresentation g) (V : FramedPresentation (g.inherit u hu))
    (l : ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation u)
    (hl : ∀ i, l.vars (T.coord i) = V.coord i) :
    T.pullback V l = overHat.map (g.restriction u hu) := by
  have hs : T.ell ≫ l.map ≫ V.k = g.restriction u hu ≫ V.j :=
    calc
      _ = (T.ell ≫ l.map) ≫ V.k := (Category.assoc T.ell l.map V.k).symm
      _ = (g.restriction u hu ≫ V.ell) ≫ V.k :=
        congrArg (· ≫ V.k) (sw340_n20_ordinary_square T V l hl)
      _ = _ := Category.assoc (g.restriction u hu) V.ell V.k
  let : IsIso (overHat.map V.j) := V.isIso_j
  exact sw340_n20_cancel_comparison overHat _ _ V.j hs

private theorem sw340_n20_zero_target (Y : AffineChart) [Subsingleton Y.ring] :
    Limits.IsZero Y.object := by
  have hc : Limits.IsZero Y.chart.complex := by
    rw [Limits.IsZero.iff_id_eq_zero]
    ext i x
    exact funext fun _ ↦ AdicCompletion.ext fun _ ↦ Subsingleton.elim _ _
  have : overHat.PreservesZeroMorphisms :=
    inferInstanceAs (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q).PreservesZeroMorphisms)
  exact overHat.map_isZero hc

end RestrictionComparisonHelpers

/-- Paper: Complete Lemma A.3.5.5 (ADI Lemma 3.5.5), p. 499. On an affine neighbourhood
`Spec R'` of `Spec R` (étale `u : R → R'`, smooth `R` with étale coordinates `g`), the
restriction `ρ_u : r dt_M ↦ u(r) dt_M` of (A.3.5.2), transported to `D(Ŝ)` by `overHat`, equals
the pullback `u^*` of Proposition A.3.4.19 (constructed by lifting the parameters and
inverting the target section) from the chart `(R, g)` to the chart `(R', u ∘ g)` carrying the
inherited coordinates. -/
theorem map_eq_restriction {R R' : CommAlgCat.{0} S} {d : ℕ} (g : Chart S R d)
    (u : R →ₐ[S] R') (hu : u.toRingHom.Etale) :
    map (X := ⟨R, d, g⟩) (Y := ⟨R', d, g.inherit u hu⟩) u = overHat.map (g.restriction u hu) := by
  rcases subsingleton_or_nontrivial R' with hzero | hnonzero
  · exact (sw340_n20_zero_target ⟨R', d, g.inherit u hu⟩).eq_of_tgt _ _
  have : Nontrivial R := u.toRingHom.domain_nontrivial
  obtain ⟨T, -⟩ := FramedPresentation.exists_of_chart g
  obtain ⟨V, l, hl⟩ := sw340_n20_exists_aligned_lift (u := u) (hu := hu) T
  exact (map_of_lift (X := ⟨R, d, g⟩) (Y := ⟨R', d, g.inherit u hu⟩) u T V l).trans
    (sw340_n20_pullback T V l hl)

/-- The completed localization `S[t][1/t]` is nonzero: evaluation at `q = 1`, `t = 1` factors
through the `h`-adic completion. -/
private theorem laurent_completion_nontrivial :
    Nontrivial (AdicCompletion (hIdeal (Localization.Away (MvPolynomial.X 0 : P[1])))
      (Localization.Away (MvPolynomial.X 0 : P[1]))) := by
  let x : P[1] := MvPolynomial.X 0
  let B' := Localization.Away x
  let ev : P[1] →+* ℤ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 1)
  have hx : IsUnit (ev x) := by
    change IsUnit (MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ : Fin 1 ↦ (1 : ℤ))
      (MvPolynomial.X 0)); rw [MvPolynomial.eval₂Hom_X']; exact isUnit_one
  let φ : B' →+* ℤ := IsLocalization.Away.lift x hx
  have hf : hIdeal B' ≤ RingHom.ker φ := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff]
    change φ (algebraMap S B' h) = 0
    rw [IsScalarTower.algebraMap_apply S P[1] B' h]
    have : φ (algebraMap P[1] B' (algebraMap S P[1] h)) = ev (algebraMap S P[1] h) :=
      IsLocalization.Away.lift_eq x hx _
    rw [this, MvPolynomial.algebraMap_eq]
    change (MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ : Fin 1 ↦ (1 : ℤ)))
      (MvPolynomial.C h) = 0
    rw [MvPolynomial.eval₂Hom_C]
    change Polynomial.eval 1 h = 0
    rw [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  let e : AdicCompletion (hIdeal B') B' →+* ℤ :=
    (Ideal.Quotient.lift _ φ (fun _ hx ↦ hf hx)).comp (AdicCompletion.evalOneₐ (hIdeal B')).toRingHom
  refine ⟨⟨0, 1, fun eq ↦ ?_⟩⟩
  have h01 := congrArg e eq
  rw [map_zero, map_one] at h01
  exact zero_ne_one h01

/-- The localization `S[t] → S[t][1/t]` is not surjective: `1/t` is not a polynomial. -/
private theorem laurent_not_surjective :
    ¬ Function.Surjective (algebraMap P[1] (Localization.Away (MvPolynomial.X 0 : P[1]))) := by
  let x : P[1] := MvPolynomial.X 0
  intro hs
  obtain ⟨p, hp⟩ := hs (IsLocalization.Away.invSelf x)
  have h1 : algebraMap P[1] (Localization.Away x) (x * p) =
      algebraMap P[1] (Localization.Away x) 1 := by
    rw [map_mul, hp, map_one, IsLocalization.Away.mul_invSelf]
  have hle : Submonoid.powers x ≤ nonZeroDivisors P[1] :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero (0 : Fin 1))
  have hinj := IsLocalization.injective (Localization.Away x) hle
  have h2 : x * p = 1 := hinj h1
  have h3 := congrArg (MvPolynomial.eval₂Hom (RingHom.id S) (fun _ : Fin 1 ↦ (0 : S))) h2
  simp only [x, map_mul, map_one, MvPolynomial.eval₂Hom_X', zero_mul] at h3
  exact zero_ne_one h3

/-- Paper: Complete Lemma A.3.5.5 (ADI Lemma 3.5.5), p. 499. Non-vacuity witness for the joint
hypotheses of `map_eq_restriction`: the polynomial line `S[t]` with its identity coordinate and
the étale localization `u : S[t] → S[t][1/t]` (not surjective). The inherited chart is genuinely
different from the source, and the restriction is nonzero in degrees `0` and `1`. Non-vanishing
of the derived object is `map_eq_restriction_object_ne_zero`. -/
theorem map_eq_restriction_witness :
    let B := CommAlgCat.of S P[1]
    let B' := CommAlgCat.of S (Localization.Away (MvPolynomial.X 0 : P[1]))
    ∃ (g : Chart S B 1) (u : B →ₐ[S] B') (hu : u.toRingHom.Etale),
      g.map = AlgHom.id S P[1] ∧
      (∀ p : P[1], u p = algebraMap P[1] (Localization.Away (MvPolynomial.X 0 : P[1])) p) ∧
      ¬ Function.Surjective u ∧
      (g.restriction u hu).f 0 ≠ 0 ∧ (g.restriction u hu).f 1 ≠ 0 := by
  intro B B'
  let g : Chart S B 1 := Graph.identityChart 1
  let u : B →ₐ[S] B' := IsScalarTower.toAlgHom S P[1] (Localization.Away (MvPolynomial.X 0 : P[1]))
  have hu : u.toRingHom.Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (MvPolynomial.X 0 : P[1]))
  have := laurent_completion_nontrivial
  exact ⟨g, u, hu, Graph.identityChart_map 1, fun _ ↦ rfl, laurent_not_surjective,
    g.restriction_f_ne_zero u hu 0 (Fin.castLEOrderEmb (Nat.zero_le 1)),
    g.restriction_f_ne_zero u hu 1 (Fin.castLEOrderEmb le_rfl)⟩

section ObjectHelpers

/-- A cochain complex of modules with a nonzero degree-`0` cocycle has nonzero image in the
derived category after extension by zero. -/
private theorem rh_Q_extend_ne_zero {A : Type} [CommRing A] (K : CochainComplex (ModuleCat.{0} A) ℕ)
    (x : K.X 0) (hx : x ≠ 0) (hdx : (K.d 0 1).hom x = 0) :
    ¬ Limits.IsZero (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) := by
  intro hz
  have h1 := (DerivedCategory.homologyFunctor (ModuleCat.{0} A) 0).map_isZero hz
  have h2 := h1.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} A) 0).app
    (K.extend ComplexShape.embeddingUpNat)).symm
  have h3 : (K.extend ComplexShape.embeddingUpNat).ExactAt (0 : ℤ) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 h2
  have h4 : K.ExactAt 0 :=
    (HomologicalComplex.extend_exactAt_iff K ComplexShape.embeddingUpNat (j := 0) (j' := (0 : ℤ))
      rfl).1 h3
  have h5 := (HomologicalComplex.exactAt_iff' K 0 0 1
    (ComplexShape.prev_eq_self _ _ (by simp)) (by simp)).1 h4
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 h5 x hdx
  apply hx
  rw [← hy]
  change (K.d 0 0).hom y = 0
  rw [K.shape 0 0 (by simp)]
  rfl

private theorem rh_jackson_one {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)
    (i : Fin d) : g.jackson i 1 = 0 := by
  have := g.jackson_mul i 1 1
  rw [mul_one, _root_.map_one (g.scaling i), mul_one, one_mul] at this
  have h2 : g.jackson i 1 + g.jackson i 1 = g.jackson i 1 + 0 := by
    rw [add_zero]; exact this.symm
  exact add_left_cancel h2

private theorem rh_complete_Ih {R : Type} [CommRing R] [Algebra S R] :
    IsAdicComplete (Ideal.span (Set.singleton h))
      (AdicCompletion (hIdeal R) R) := by
  have hc : IsAdicComplete (hIdeal R) (AdicCompletion (hIdeal R) R) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have hI : Ideal.map (algebraMap S R) (Ideal.span (Set.singleton h)) = hIdeal R := by
    rw [hIdeal, Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  have hc' : IsAdicComplete (Ideal.map (algebraMap S R) (Ideal.span (Set.singleton h)))
      (AdicCompletion (hIdeal R) R) := by
    rw [hI]; exact hc
  exact (IsAdicComplete.map_algebraMap_iff (Ideal.span (Set.singleton h))
    (AdicCompletion (hIdeal R) R)).1 hc'

/-- The completed Aomoto–Jackson complex of a chart over a ring with nontrivial completion has
nonzero image in `D(Ŝ)`: the constant function `1` is a nonzero cocycle in degree `0`. -/
private theorem rh_overHat_ne_zero {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)
    [Nontrivial (AdicCompletion (hIdeal R) R)] : ¬ Limits.IsZero (overHat.obj g.complex) := by
  let ω0 : g.complex.X 0 := fun _ ↦ (1 : AdicCompletion (hIdeal R) R)
  refine rh_Q_extend_ne_zero
    ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex)
    (AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X 0) ω0) ?_ ?_
  · intro h0
    let J0 : Fin 0 ↪o Fin d := Fin.castLEOrderEmb (Nat.zero_le d)
    let proj : g.complex.X 0 →ₗ[S] AdicCompletion (hIdeal R) R := LinearMap.proj J0
    have h1 : AdicCompletion.map (Ideal.span (Set.singleton h)) proj
        (AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X 0) ω0) = 0 := by
      have : (AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X 0) ω0) = 0 := h0
      rw [this, map_zero]
    rw [AdicCompletion.map_of] at h1
    have hinj := ((AdicCompletion.of_bijective_iff (I := Ideal.span (Set.singleton h))
      (M := AdicCompletion (hIdeal R) R)).2 rh_complete_Ih).1
    exact one_ne_zero (hinj (h1.trans (map_zero _).symm))
  · have hd : ∀ r, g.complex.d r (r + 1) = ModuleCat.ofHom (g.differential r) := fun r ↦ by
      simp only [Chart.complex, CochainComplex.of_d]
    have hω : g.differential 0 ω0 = 0 := by
      funext J
      rw [g.differential_apply 0 ω0 J]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      change (-1 : S) ^ a.val • g.jackson (J a) 1 = 0
      rw [rh_jackson_one, smul_zero]
    change (AdicCompletion.map (Ideal.span (Set.singleton h)) (g.complex.d 0 1).hom)
      (AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X 0) ω0) = 0
    rw [AdicCompletion.map_of, hd 0]
    change AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X 1)
      (g.differential 0 ω0) = 0
    rw [hω]
    exact map_zero (AdicCompletion.of (Ideal.span (Set.singleton h)) (g.complex.X 1))

end ObjectHelpers

/-- Paper: Complete Lemma A.3.5.5 (ADI Lemma 3.5.5), p. 499. Non-vacuity of the derived side of
`map_eq_restriction` in the witness situation: the object of the inherited chart on the Laurent
line `S[t][1/t]` is nonzero in `D(Ŝ)`. -/
theorem map_eq_restriction_object_ne_zero (g : Chart S (CommAlgCat.of S P[1]) 1)
    (u : CommAlgCat.of S P[1] →ₐ[S] CommAlgCat.of S (Localization.Away (MvPolynomial.X 0 : P[1])))
    (hu : u.toRingHom.Etale) :
    ¬ Limits.IsZero (AffineChart.object
      ⟨CommAlgCat.of S (Localization.Away (MvPolynomial.X 0 : P[1])), 1, g.inherit u hu⟩) := by
  have := laurent_completion_nontrivial
  exact rh_overHat_ne_zero (g.inherit u hu)

end AffineChart

end Masullo.ADI
