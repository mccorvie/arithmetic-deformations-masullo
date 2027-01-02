module

public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite_Geometry
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Initial_Cuts
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Refinement
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StablySheafy

/-!
# Strong Noetherianness of a whole Tate chart

Paper: Complete I.3.5.3.1, pp. 102–103.
Start from a standard rational refinement of a cover by strongly Noetherian
charts. If strong Noetherianness fails, keep a side where it fails at each
binary comparison. After finitely many comparisons one denominator dominates
all the numerators, so the remaining chart lies inside a member of the cover.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial

open TauCeti.Huber Filter Topology

open CategoryTheory TopologicalSpace TauCeti TauCeti.AdicSpace TauCeti.ValuationSpectrum
open TauCeti.PreAdicSpace (IsOpenImmersion)
open PairOfDefinition AnalyticSite
open scoped Classical

section

variable {A B : TateChart.{0}}

private theorem point (hB : ¬ IsStronglyNoetherian B.R) : Nonempty B.space.obj := by
  by_contra he
  have h : spa B.pair.plus = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun v hv => he ⟨(ofPairHomeomorph B.pair B.sheaf).symm ⟨v, hv⟩⟩)
  have := (spa_eq_empty_iff_subsingleton B.pair.plus B.pair.isRingOfIntegralElements).mp h
  exact hB inferInstance

private theorem transfer (h : B.space ⟶ A.space) (x : B.space.obj) (t w : A.R) :
    (ofPairHomeomorph A.pair A.sheaf (h.hom.base x)).val.toValuativeRel.vle t w ↔
      (ofPairHomeomorph B.pair B.sheaf x).val.toValuativeRel.vle (ringMap h t) (ringMap h w) := by
  let φ := ofPairHomEquiv A.sheaf B.sheaf h
  have eq := ofPairHomeomorph_comapOfPair_apply A.sheaf B.sheaf φ x
  erw [comapOfPair_ofPairHomEquiv A.sheaf B.sheaf h] at eq
  erw [eq, Pair.Hom.spaComap_val, comap_vle]
  rfl

private theorem inner (u : B.Rˣ) (f : B.R) {x : B.space.obj}
    (hx : x ∈ domain B (↑u⁻¹ * f) true) :
    (ofPairHomeomorph B.pair B.sheaf x).val.toValuativeRel.vle f u := by
  unfold domain at hx
  rw [laurentCoverOpen_inv_mul_true] at hx
  exact ((mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp hx)).2.1 f
    (Finset.mem_insert_self _ _)

private theorem outer (u : B.Rˣ) (f : B.R) {x : B.space.obj}
    (hx : x ∈ domain B (↑u⁻¹ * f) false) :
    (ofPairHomeomorph B.pair B.sheaf x).val.toValuativeRel.vle u f := by
  unfold domain at hx
  rw [laurentCoverOpen_inv_mul_false] at hx
  exact ((mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp hx)).2.1 u
    (Finset.mem_singleton_self _)

private theorem outerUnit {C : TateChart.{0}} (k : C.space ⟶ B.space) (u : B.Rˣ) (f : B.R)
    (hp : Piece {false} (↑u⁻¹ * f) (ringMap k)) : IsUnit (ringMap k f) := by
  obtain ⟨y, hy, _⟩ := (show ∃ y, ringMap k (↑u⁻¹ * f) * y = 1 ∧ IsPowerBounded y from
    hp.bound false rfl)
  rw [map_mul] at hy
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (hy ▸ isUnit_one))

/-- Keep the current denominator invertible, replacing it by the next numerator
on the outer piece. All earlier bounds still hold after each replacement. -/
private theorem dominate (hA : ¬ IsStronglyNoetherian A.R) (π : A.Rˣ) (S : Finset A.R) :
    ∃ (B : TateChart.{0}) (h : B.space ⟶ A.space) (w : A.R),
      Controlled h ∧ ¬ IsStronglyNoetherian B.R ∧ (w = π ∨ w ∈ S) ∧ IsUnit (ringMap h w) ∧
      ∀ x : B.space.obj, ∀ t ∈ S,
        (ofPairHomeomorph A.pair A.sheaf (h.hom.base x)).val.toValuativeRel.vle t w := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨A, 𝟙 _, π, controlledId A, hA, Or.inl rfl, π.isUnit.map _, by simp⟩
  | @insert t S _ ih =>
    obtain ⟨B, h, w, hc, hn, hw, hu, hd⟩ := ih
    let u := hu.unit
    let f := ringMap h t
    obtain ⟨b, C, k, hk, hC, hr, hp⟩ := hc.shrink hn (↑u⁻¹ * f)
    have mem (x : C.space.obj) : k.hom.base x ∈ domain B (↑u⁻¹ * f) b :=
      hr.le ⟨x, rfl⟩
    cases b
    · refine ⟨C, k ≫ h, t, hk, hC, Or.inr (Finset.mem_insert_self _ _), ?_, ?_⟩
      · rw [mapComp]
        exact outerUnit k u f hp
      · intro x z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (valuation_le_iff _ _ _).mp le_rfl
        · have hwt := (transfer h (k.hom.base x) w t).mpr (outer u f (mem x))
          exact ValuativeRel.vle_trans (self := (ofPairHomeomorph A.pair A.sheaf
            (h.hom.base (k.hom.base x))).val.toValuativeRel) (hd (k.hom.base x) z hz) hwt
    · refine ⟨C, k ≫ h, w, hk, hC, hw.imp_right (Finset.mem_insert_of_mem), ?_, ?_⟩
      · rw [mapComp]
        exact hu.map (ringMap k)
      · intro x z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (transfer h (k.hom.base x) z w).mpr (inner u f (mem x))
        · exact hd (k.hom.base x) z hz

private theorem refineStandard (hA : ¬ IsStronglyNoetherian A.R) {S : Finset A.R}
    (hS : Ideal.span (S : Set A.R) = ⊤) :
    ∃ (B : TateChart.{0}) (h : B.space ⟶ A.space) (w : A.R),
      Controlled h ∧ ¬ IsStronglyNoetherian B.R ∧ w ∈ S ∧
      ∀ x : B.space.obj, (ofPairHomeomorph A.pair A.sheaf (h.hom.base x)).val ∈
        rationalSubset A.pair.plus S w := by
  obtain ⟨π, hπ⟩ := exists_unit_forall_mem_spa_exists_vlt A.pair.plus hS
  obtain ⟨B, h, w, hc, hn, hw, hu, hd⟩ := dominate hA π S
  refine ⟨B, h, w, hc, hn, hw.resolve_left ?_, fun x => ?_⟩
  · rintro rfl
    obtain ⟨x⟩ := point hn
    let v := ofPairHomeomorph A.pair A.sheaf (h.hom.base x)
    obtain ⟨t, ht, hlt⟩ := hπ v.val v.property
    exact not_le.mpr ((valuation_lt_iff _ _ _).mpr hlt) ((valuation_le_iff _ _ _).mpr (hd x t ht))
  · refine (mem_rationalSubset_iff _ _ _ _).mpr ⟨Subtype.property _, hd x, fun hz => ?_⟩
    have hl := (transfer h x w 0).mp hz
    rw [map_zero, ← valuation_le_iff, map_zero] at hl
    exact (hu.map (ofPairHomeomorph B.pair B.sheaf x).val.valuation).ne_zero
      (le_antisymm hl zero_le)

private theorem strongAround (hA : A.space.IsLocallyNoetherianAnalytic) (x : A.space.obj) :
    ∃ (T : TateChart.{0}) (l : T.space ⟶ A.space), IsStronglyNoetherian T.R ∧
      IsOpenImmersion l.hom ∧ x ∈ Set.range l.hom.base := by
  obtain ⟨W, hW, hx, _⟩ := Opens.isBasis_iff_nbhd.mp
    hA.isBasis_stronglyNoetherianAffinoidOpens (U := ⊤) (Opens.mem_top x)
  obtain ⟨R, _, _, _, _, _, _, _, _, P, D, hD, ⟨e⟩⟩ :=
    (PreAdicSpace.isStronglyNoetherianAffinoid_iff _).mp
      ((PreAdicSpace.mem_propOpens_iff _).mp hW)
  have hR : IsStablySheafyRing.{0,0} R := isStablySheafyRing_of_isStronglyNoetherian
  have hP := hR.isSheafyRing.isSheafyForEveryPresentation P.isRingOfIntegralElements
  let T : TateChart.{0} := { R := R, pair := P, sheaf := hP }
  let E : T.space ≅ A.space.restrict W := (ofPairIsoOfPresentation P hP D hD) ≪≫
    ObjectProperty.isoMk PreAdicSpace.isAdic e.symm
  refine ⟨T, E.hom ≫ A.space.ofRestrict W, inferInstance, inferInstance,
    E.inv.hom.base ⟨x, hx⟩, ?_⟩
  exact Eq.trans (congrArg (fun k : A.space.restrict W ⟶ A.space => k.hom.base ⟨x, hx⟩)
    (E.inv_hom_id_assoc (A.space.ofRestrict W))) (ofRestrict_base_apply A.space W _)

/-- A complete sheafy Tate chart on a locally Noetherian analytic adic space is
strongly Noetherian on the entire chart. Flatness in the binary descent step is
only used on rational localizations of already strongly Noetherian pieces. -/
theorem strongOfLocal (A : TateChart.{0}) (hA : A.space.IsLocallyNoetherianAnalytic) :
    IsStronglyNoetherian A.R := by
  choose T l hn hl hx using strongAround hA
  let e := ofPairHomeomorph A.pair A.sheaf
  let V (x : A.space.obj) : Set (spa A.pair.plus) := e.symm ⁻¹' Set.range (l x).hom.base
  have ho (x) : IsOpen (V x) := by
    have := hl x
    exact (l x).hom.isOpenEmbedding.isOpen_range.preimage e.symm.continuous
  have cover : ⋃ x, V x = Set.univ :=
    Set.iUnion_eq_univ_iff.mpr fun v => ⟨e.symm v, hx _⟩
  obtain ⟨S, hS, hs⟩ :=
    exists_span_eq_top_forall_rationalSubset_subset_of_isOpen_of_iUnion_eq_univ
      A.pair.plus A.pair.isRingOfIntegralElements V ho cover
  by_contra bad
  obtain ⟨B, h, w, hc, hb, hw, hm⟩ := refineStandard bad hS
  obtain ⟨x, hsub⟩ := hs w hw
  refine hb (hc.strong (l x) (hn x) (hl x) ?_)
  rintro _ ⟨y, rfl⟩
  have hy : e.symm (e (h.hom.base y)) ∈ Set.range (l x).hom.base := hsub (hm y)
  erw [e.symm_apply_apply] at hy
  exact hy

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial
