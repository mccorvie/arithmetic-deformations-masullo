module

public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite_Geometry
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift_Approximation
import TauCeti.RingTheory.Huber.ModuleTopology.EtaleCancellation
import TauCeti.RingTheory.Huber.ModuleTopology.FiniteEtale
import TauCeti.RingTheory.Huber.OpenMapping
import Mathlib.RingTheory.Etale.Pi
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Sections of a split finite chart

Paper: Complete I.3.5.3.1, pp. 102–103. For the finite étale step at an affinoid stage,
a product decomposition over the base gives actual sections. At each adic point exactly
one coordinate idempotent lies outside the support. Multiplication by this idempotent
reduces every valuation comparison to the corresponding coordinate.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement

open CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
  (pointAt pointAt_map chart_noetherian)

section Sections

variable {P D : TateChart.{0}} {p : D.space ⟶ P.space} {n : ℕ}

/-- For a finite morphism of Huber pairs, the splitting already implies the
finite étale chart condition used to construct the sections. -/
theorem finiteChart_of_stageSplit
    (hp : (ofPairHomEquiv P.sheaf D.sheaf p).IsFinite) (e : D.R ≃+* (Fin n → P.R))
    (he : ∀ x i, e ((ofPairHomEquiv P.sheaf D.sheaf p).toRingHom x) i = x) :
    FiniteChart p := by
  let φ := ofPairHomEquiv P.sheaf D.sheaf p
  let := φ.toRingHom.toAlgebra
  let E : D.R ≃ₐ[P.R] (Fin n → P.R) := AlgEquiv.ofCommutes e fun x ↦ funext (he x)
  have hfin : Module.Finite P.R D.R := Module.Finite.equiv E.symm.toLinearEquiv
  have het : Algebra.Etale P.R D.R := Algebra.Etale.of_equiv E.symm
  have : ContinuousSMul P.R D.R :=
    continuousSMul_of_algebraMap P.R D.R φ.continuous_toRingHom
  have : (uniformity D.R).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact ⟨hfin, het, IsTateRing.isModuleTopology (A := P.R) (M := D.R), hp.plus_eq⟩

private theorem exists_stageSheet_map (hp : FiniteChart p) (e : D.R ≃+* (Fin n → P.R))
    (he : ∀ x i, e ((ofPairHomEquiv P.sheaf D.sheaf p).toRingHom x) i = x)
    (i : Fin n) :
    ∃ s : P.space ⟶ D.space, ∀ b, (ofPairHomEquiv D.sheaf P.sheaf s).toRingHom b = e b i := by
  let t := (Pi.evalRingHom (fun _ : Fin n ↦ P.R) i).comp e.toRingHom
  have ht : t.comp (ofPairHomEquiv P.sheaf D.sheaf p).toRingHom =
      (Pair.Hom.id P.pair).toRingHom := by
    rw [Pair.Hom.toRingHom_id]
    exact RingHom.ext fun x ↦ he x i
  obtain ⟨φ, hφ⟩ := Pair.Hom.IsFiniteEtale.exists_hom hp (Pair.Hom.id P.pair) t ht
  refine ⟨(ofPairHomEquiv D.sheaf P.sheaf).symm φ, fun b ↦ ?_⟩
  rw [Equiv.apply_symm_apply, hφ]
  rfl

/-- The section of the split finite chart given by the `i`-th coordinate on functions. -/
def stageSheet (hp : FiniteChart p) (e : D.R ≃+* (Fin n → P.R))
    (he : ∀ x i, e ((ofPairHomEquiv P.sheaf D.sheaf p).toRingHom x) i = x)
    (i : Fin n) : P.space ⟶ D.space :=
  (exists_stageSheet_map hp e he i).choose

/-- Pullback along the section evaluates the given product decomposition at `i`. -/
theorem stageSheet_apply (hp : FiniteChart p) (e : D.R ≃+* (Fin n → P.R))
    (he : ∀ x i, e ((ofPairHomEquiv P.sheaf D.sheaf p).toRingHom x) i = x)
    (i : Fin n) (b : D.R) :
    (ofPairHomEquiv D.sheaf P.sheaf (stageSheet hp e he i)).toRingHom b = e b i :=
  (exists_stageSheet_map hp e he i).choose_spec b

/-- Each coordinate gives a section over the splitting chart. -/
theorem stageSheet_section (hp : FiniteChart p) (e : D.R ≃+* (Fin n → P.R))
    (he : ∀ x i, e ((ofPairHomEquiv P.sheaf D.sheaf p).toRingHom x) i = x)
    (i : Fin n) : stageSheet hp e he i ≫ p = 𝟙 P.space := by
  apply (ofPairHomEquiv P.sheaf P.sheaf).injective
  erw [ofPairHomEquiv_comp P.sheaf D.sheaf P.sheaf _ p, ofPairHomEquiv_id]
  apply Pair.Hom.ext
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_id]
  refine RingHom.ext fun x ↦ ?_
  rw [RingHom.comp_apply, stageSheet_apply, he, RingHom.id_apply]

private theorem finiteChart_of_triangle {A B C : TateChart.{0}} {f : B.space ⟶ A.space}
    {u : C.space ⟶ B.space} {v : C.space ⟶ A.space} (hf : FiniteChart f)
    (hv : FiniteChart v) (hu : u ≫ f = v) : FiniteChart u := by
  subst v
  erw [FiniteChart, ofPairHomEquiv_comp A.sheaf B.sheaf C.sheaf] at hv
  exact Pair.Hom.IsFiniteEtale.of_comp (Pair.Hom.IsFiniteEtale.etale hf) hv

/-- The sections themselves are finite étale chart maps. -/
theorem stageSheet_finite (hp : FiniteChart p) (e : D.R ≃+* (Fin n → P.R))
    (he : ∀ x i, e ((ofPairHomEquiv P.sheaf D.sheaf p).toRingHom x) i = x)
    (i : Fin n) : FiniteChart (stageSheet hp e he i) := by
  refine finiteChart_of_triangle hp ?_ (stageSheet_section hp e he i)
  erw [FiniteChart, ofPairHomEquiv_id]
  exact Pair.Hom.isFiniteEtale_id _

end Sections

section Coordinates

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

private theorem unique_coordinate (e : S ≃+* (Fin n → R)) (v : Spv S) :
    ∃! i : Fin n, e.symm (Pi.single i 1) ∉ v.supp := by
  let I := v.supp.comap e.symm.toRingHom
  have hI : I.IsPrime := inferInstance
  have hex : ∃ i : Fin n, (Pi.single i 1 : Fin n → R) ∉ I := by
    by_contra! h
    apply hI.ne_top
    rw [← top_le_iff, ← Ideal.span_single_eq_top (fun _ : Fin n ↦ R)]
    exact Ideal.span_le.mpr (Set.range_subset_iff.mpr h)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  have hz : (Pi.single i 1 : Fin n → R) * Pi.single j 1 = 0 := by
    rw [← Pi.single_mul_right, Pi.single_eq_of_ne hji, zero_mul, Pi.single_zero]
  exact (hI.mul_mem_iff_mem_or_mem.mp (hz ▸ I.zero_mem)).elim hi hj

private theorem coordinate_comap_iff (e : S ≃+* (Fin n → R)) (r : R →+* S)
    (he : ∀ x i, e (r x) i = x) (i : Fin n) (t : S →+* R) (ht : ∀ b, t b = e b i)
    (v : Spv S) :
    comap t (comap r v) = v ↔ e.symm (Pi.single i 1) ∉ v.supp := by
  constructor
  · intro h
    rw [← h, supp_comap, Ideal.mem_comap, ht, RingEquiv.apply_symm_apply, Pi.single_eq_same]
    exact Ideal.IsPrime.one_notMem inferInstance
  · intro hi
    let u := e.symm (Pi.single i 1)
    have hu : ¬ v.toValuativeRel.vle u 0 := (mem_supp_iff v u).not.mp hi
    have hmul (b : S) : r (t b) * u = b * u := by
      apply e.injective
      rw [map_mul, map_mul, RingEquiv.apply_symm_apply, ← Pi.single_mul_right,
        ← Pi.single_mul_right, he, ht]
    apply ValuationSpectrum.ext'
    intro x y
    rw [comap_vle, comap_vle]
    constructor
    · intro h
      apply v.toValuativeRel.vle_mul_cancel hu
      rw [← hmul x, ← hmul y]
      exact v.toValuativeRel.mul_vle_mul_left h u
    · intro h
      apply v.toValuativeRel.vle_mul_cancel hu
      rw [hmul, hmul]
      exact v.toValuativeRel.mul_vle_mul_left h u

end Coordinates

section Points

variable {P D : TateChart.{0}} {p : D.space ⟶ P.space} {n : ℕ}

/-- Each point belongs to the unique sheet selected by its valuation. The claim also
covers the empty product, since in that case the product has no adic points. -/
theorem stageSheet_unique (hp : FiniteChart p) (e : D.R ≃+* (Fin n → P.R))
    (he : ∀ x i, e ((ofPairHomEquiv P.sheaf D.sheaf p).toRingHom x) i = x)
    (d : D.space.obj) :
    ∃! i : Fin n, (stageSheet hp e he i).hom.base (p.hom.base d) = d := by
  refine (existsUnique_congr fun i ↦ ?_).mpr (unique_coordinate e (pointAt D d).val)
  have hinj : Function.Injective (pointAt D) :=
    (ofPairHomeomorph D.pair D.sheaf).injective
  rw [← hinj.eq_iff, pointAt_map, pointAt_map, Subtype.ext_iff,
    Pair.Hom.spaComap_val, Pair.Hom.spaComap_val]
  exact coordinate_comap_iff e _ he i _ (stageSheet_apply hp e he i) _

/-- The coordinate sections jointly cover the split chart on adic points. -/
theorem stageSheet_cover (hp : FiniteChart p) (e : D.R ≃+* (Fin n → P.R))
    (he : ∀ x i, e ((ofPairHomEquiv P.sheaf D.sheaf p).toRingHom x) i = x)
    (d : D.space.obj) : ∃ i : Fin n, d ∈ Set.range (stageSheet hp e he i).hom.base := by
  obtain ⟨i, hi, _⟩ := stageSheet_unique hp e he d
  exact ⟨i, p.hom.base d, hi⟩

end Points

section Pullback

variable {A C P D : TateChart.{0}} {g : C.space ⟶ A.space} {h : P.space ⟶ A.space}
  {p : D.space ⟶ P.space} {q : D.space ⟶ C.space} {n : ℕ}

/-- Projecting each section to the original chart gives a morphism over the base. -/
theorem stageSheet_over (sq : IsPullback p q h g)
    (hp : FiniteChart p) (e : D.R ≃+* (Fin n → P.R))
    (he : ∀ x i, e ((ofPairHomEquiv P.sheaf D.sheaf p).toRingHom x) i = x)
    (i : Fin n) : (stageSheet hp e he i ≫ q) ≫ g = h := by
  rw [Category.assoc, ← sq.w, ← Category.assoc, stageSheet_section, Category.id_comp]

/-- When both original charts are finite étale, so are the projected sections. -/
theorem stageSheet_comp_finite (sq : IsPullback p q h g) (hg : FiniteChart g)
    (hh : FiniteChart h) (hp : FiniteChart p) (e : D.R ≃+* (Fin n → P.R))
    (he : ∀ x i, e ((ofPairHomEquiv P.sheaf D.sheaf p).toRingHom x) i = x)
    (i : Fin n) : FiniteChart (stageSheet hp e he i ≫ q) :=
  finiteChart_of_triangle hg hh (stageSheet_over sq hp e he i)

/-- Every compatible pair of adic points is realized by a projected section.
Only the leg `g` needs to be finite étale for the point lifting argument. -/
theorem exists_stageSheet_comp [IsStronglyNoetherian P.R] (sq : IsPullback p q h g)
    (hg : FiniteChart g) (hp : FiniteChart p) (e : D.R ≃+* (Fin n → P.R))
    (he : ∀ x i, e ((ofPairHomEquiv P.sheaf D.sheaf p).toRingHom x) i = x)
    (z : P.space.obj) (y : C.space.obj) (hzy : h.hom.base z = g.hom.base y) :
    ∃ i : Fin n, (stageSheet hp e he i ≫ q).hom.base z = y := by
  obtain ⟨d, hd, hdq⟩ := exists_pullback_point sq (chart_noetherian P)
    (.of_isFiniteEtale hg.geom) z y hzy
  obtain ⟨i, hi, _⟩ := stageSheet_unique hp e he d
  exact ⟨i, by rw [comp_hom_base_apply, ← hd, hi, hdq]⟩

end Pullback

end Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement
