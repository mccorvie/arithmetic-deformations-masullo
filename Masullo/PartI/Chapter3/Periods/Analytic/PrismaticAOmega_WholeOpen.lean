module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeLocal
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_StageOpen
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_StageRank

/-!
# The ordinary affinoids in a Laurent square

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.5.
The original chart function stays fixed under an arbitrary map of a
stage to the chart. Each of the three pullback opens is affinoid and
strongly noetherian. The inverse on the right is tested at all points.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open TauCeti Huber Perfectoid SharpResidue AnalyticSite AdicSpace
open LaurentApproximation Ordinary LocalizedTower
open scoped nonZeroDivisors Classical
open Refinement ValuationSpectrum
open PreAdicSpace (IsOpenImmersion)
open Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots (pointAt)

namespace Ordinary

variable {A B : TateChart.{0}} {h : A.R} {i : B.space ⟶ A.space}

theorem presentsLeft (hi : IsLaurentSide h true i) : Presents i (Side.left.domain A h) := by
  refine ⟨hi.2.1, Set.ext fun x ↦ ?_⟩
  let v := ofPairHomeomorph A.pair A.sheaf x
  rw [hi.mem_range_iff]
  change v.val.toValuativeRel.vle h 1 ↔ v ∈ spaBasicOpen A.pair.plus {1, h} 1
  rw [mem_spaBasicOpen, mem_rationalSubset_iff]
  refine ⟨fun he ↦ ⟨v.property, ?_, v.val.toValuativeRel.not_vle_one_zero⟩,
    fun H ↦ H.2.1 h (by simp)⟩
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact (v.val.toValuativeRel.vle_total 1 1).elim id id
  rwa [Finset.mem_singleton.mp ht]

theorem presentsRight (hi : IsLaurentSide h false i) : Presents i (Side.right.domain A h) := by
  refine ⟨hi.2.1, Set.ext fun x ↦ ?_⟩
  rw [hi.mem_range_iff]
  change _ ↔ ofPairHomeomorph A.pair A.sheaf x ∈ spaBasicOpen A.pair.plus {1} h
  rw [mem_spaBasicOpen]
  exact (mem_rationalSubset_singleton_one_iff
    (ofPairHomeomorph A.pair A.sheaf x).property h).symm

private theorem unit_right (hi : IsLaurentSide h false i) : IsUnit (ringMap i h) := by
  apply isUnit_stageRank_of_range i
  intro x hx
  have hv := (hi.mem_range_iff x).mp hx
  intro hz
  exact (pointAt A x).val.toValuativeRel.not_vle_one_zero
    ((pointAt A x).val.toValuativeRel.vle_trans hv ((mem_supp_iff _ _).mp hz))

/-- Clearing a power of p on the right Laurent chart provides the inverse
of any previously chosen integral numerator of the function. -/
theorem cleared_right {p : Nat.Primes} [Fact p.val.Prime]
    (hi : IsLaurentSide h false i) (hp : IsPseudoUniformizer (p.val : A.R))
    {x : adicPlus.obj (op A.space)} {n : ℕ}
    (hx : (p.val : A.R) ^ n * h = (chartPlus A x).val) :
    ClearedInverse p.val (adicPlus.map i.op x) := by
  obtain ⟨w, hw⟩ := (unit_right hi).exists_right_inv
  obtain ⟨m, y, hy⟩ := exists_numerator (pseudoMap hp i) w
  refine ⟨n + m, y, (chartPlus B).injective (Subtype.ext ?_)⟩
  rw [map_mul, map_pow, map_natCast, Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast,
    pull_val, ← hx, ← hy, map_mul, map_pow, map_natCast, mul_mul_mul_comm, hw, mul_one, pow_add]

section

variable {X Y Z : AdicSpace.{0}}

private theorem same_open (r : Y ⟶ X) (s : Z ⟶ X)
    [IsOpenImmersion r.hom] [IsOpenImmersion s.hom]
    (he : Set.range r.hom.base = Set.range s.hom.base) : Nonempty (Y ≅ Z) := by
  let a := liftOfIsOpenImmersion s r he.le
  let b := liftOfIsOpenImmersion r s he.ge
  have ha : a ≫ s = r := liftOfIsOpenImmersion_fac _ _ _
  have hb : b ≫ r = s := liftOfIsOpenImmersion_fac _ _ _
  exact ⟨⟨a, b, by rw [← cancel_mono r, Category.assoc, hb, ha, Category.id_comp],
    by rw [← cancel_mono s, Category.assoc, ha, hb, Category.id_comp]⟩⟩

/-- Strong affinoidness of a pullback of any of the three ordinary opens. -/
theorem affinoid_pull (hx : Affinoid X) (b : X ⟶ A.space) (k : Side) (h : A.R)
    {r : Y ⟶ X} (hr : Presents r (b.hom.base ⁻¹' k.domain A h)) : Affinoid Y := by
  obtain ⟨C, hc, ⟨e⟩⟩ := hx
  have sq : IsPullback (𝟙 Y) (r ≫ e.inv) r e.hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨ho, he⟩ := hr.baseChange sq
  let z := ringMap (e.hom ≫ b) h
  obtain ⟨D, j, hd, hj, eq⟩ := exists_rational_chart (B := C) (k.nums z) (k.den z) (k.open_span z)
  refine ⟨D, hd, same_open j (r ≫ e.inv) ?_⟩
  exact eq.trans ((k.preimage h (e.hom ≫ b)).symm.trans he.symm)

end

end Ordinary

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
