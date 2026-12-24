module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_List
public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Fraction
import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Read_Imports

/-! # Reading a single chart projection on the special fibre -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.PDFrame
open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site.ChartLabels
local notation "Δ" => SimplexCategory
local notation "Sm" => smoothRings.FullSubcategory
variable (U : Sm) (V : generatingSets U.obj) (a : Δ) (n : ℕ+)
local notation "L" => listLabel U V
local notation "P" => listPresentation L a
local notation "D" => stageRing U V a.len
local notation "t" => (a, op (1 : ℕ+), op n)
local notation "T" => (Ambient.Bf (Presentation.toAmbient (ToricPresentation.toPresentation P)) (Presentation.J (ToricPresentation.toPresentation P)))

private theorem existsRead :
    ∃ b : ((chartLevels _).obj L).obj t →+* (D ⧸ (pdSystem (D).dividedPowers).level n.val),
      ∀ x : T, b (chartRes L t x) = Ideal.Quotient.mk _ (show D from (P).fractional.rho x) := by
  let q := chartRes L t
  let f := (Ideal.Quotient.mk ((pdSystem (D).dividedPowers).level n.val)).comp (P).fractional.rho
  have h : RingHom.ker q ≤ RingHom.ker f := by
    rw [chartRes_ker, show (op (1 : ℕ+)).unop.val = 1 from rfl, pow_one]
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (level_le (P).fractional n.val hx)
  let e := RingHom.quotientKerEquivOfSurjective (chartRes_surjective L t)
  refine ⟨(Ideal.Quotient.lift _ f h).comp e.symm.toRingHom, fun x => ?_⟩
  have he : e.symm (q x) = Ideal.Quotient.mk _ x :=
    e.symm_apply_eq.mpr (RingHom.quotientKerEquivOfSurjective_apply_mk (chartRes_surjective L t) x).symm
  exact (congrArg (Ideal.Quotient.lift _ f h) he).trans (Ideal.Quotient.lift_mk _ _ _)

/-- The h = 0 chart at order n maps to the corresponding factorial quotient. -/
def read : ((chartLevels _).obj L).obj t →+* (D ⧸ (pdSystem (D).dividedPowers).level n.val) :=
  (existsRead U V a n).choose

theorem read_res (x : T) :
    read U V a n (chartRes L t x) = Ideal.Quotient.mk _ (show D from (P).fractional.rho x) :=
  (existsRead U V a n).choose_spec x

theorem read_point (j : Fin (a.len+1)) (v : V.val) :
    read U V a n (chartPoint L t j v) =
    Ideal.Quotient.mk _ (stageVariable U V j (V.val.equivFin v)) :=
  (read_res U V a n _).trans (congrArg
    (Ideal.Quotient.mk ((pdSystem (D).dividedPowers).level n.val))
    (rho_coeff (P).fractional (MvPolynomial.X (finProdFinEquiv (j, V.val.equivFin v)))))

theorem read_proj (x : (DV U V).obj a) :
    (listSpecialEquiv U V a (modOne _ x)).val n.val =
      read U V a n (listProj U V a 1 n x) := by
  obtain ⟨b,hb⟩ := chartRes_surjective L (a,op n,op n) (listProj U V a n n x)
  have hv := listProj_reduce U V a (s := n) (r := n) (s' := 1) (r' := n)
    (show 1 ≤ n from n.pos) le_rfl x b hb
  exact (listSpecial_residue U V a x n b hb).trans
    ((read_res U V a n b).symm.trans (congrArg (read U V a n) hv))

private theorem factor_zero {R : Type} [CommRing R] {I J : Ideal R}
    (h : I = J) (x : R ⧸ I) (hx : Ideal.Quotient.factor h.le x = 0) : x = 0 := by
  subst J
  rwa [Ideal.Quotient.factor_eq, RingHom.id_apply] at hx

private theorem read_zero (x : ((chartLevels _).obj L).obj (a,op 1,op 1))
    (hx : chartAug L (a,op 1,op 1) x = 0) : read U V a 1 x = 0 := by
  obtain ⟨b,rfl⟩ := chartRes_surjective L _ x
  let z : Masullo.ADII.Site.Stage := ⟨U,V,a,1,1⟩
  have he : z.augmentation (Ideal.Quotient.mk _ b) = 0 :=
    ((listIndex L (a,op 1,op 1)).augmentation_res b).symm.trans
      ((chartAug_mk L _ _).symm.trans hx)
  erw [z.augmentation_mk, map_eq_zero_iff _ (fiberEquiv U).injective] at he
  have hz : z.presentation.specialAug (z.orderRing.rho b) = 0 :=
    factor_zero (by rw [level, pow_one]) _ he
  rw [read_res, Ideal.Quotient.eq_zero_iff_mem, show (1 : ℕ+).val = 1 from rfl,
    factorialLevel_one]
  exact (show z.orderRing.rho b ∈ z.presentation.specialEnvelope.object.ideal by
    rw [← z.presentation.ker_specialAug]
    exact hz)

theorem residue_eq (x y : (DV U V).obj a)
    (he : chartAug L (a,op 1,op 1) (listProj U V a 1 1 x) =
      chartAug L (a,op 1,op 1) (listProj U V a 1 1 y)) :
    Ideal.Quotient.mk (pdCompletion D).ideal (listSpecialEquiv U V a (modOne _ x)) =
    Ideal.Quotient.mk _ (listSpecialEquiv U V a (modOne _ y)) := by
  rw [Ideal.Quotient.eq, ← map_sub, ← map_sub, mem_pdCompletion_ideal_iff]
  refine (read_proj U V a 1 (x-y)).trans (read_zero U V a _ ?_)
  change chartAug L _ ((listProj U V a 1 1).hom (x-y)) = 0
  erw [map_sub, map_sub, he, sub_self]

theorem residue_point (x : (DV U V).obj a) (j : Fin (a.len+1)) (v : V.val)
    (he : chartAug L (a,op 1,op 1) (listProj U V a 1 1 x) = v.val) :
    listSpecialEquiv U V a (modOne _ x) -
      toPDCompletion _ (stageVariable U V j (V.val.equivFin v)) ∈ (pdCompletion D).ideal := by
  rw [mem_pdCompletion_ideal_iff]
  change (listSpecialEquiv U V a (modOne _ x)).val 1 -
    (toPDCompletion D (stageVariable U V j (V.val.equivFin v))).val 1 = 0
  let u := (a,op (1 : ℕ+),op (1 : ℕ+))
  have h : chartAug L u ((show ((chartLevels _).obj L).obj u from listProj U V a 1 1 x) - chartPoint L u j v) = 0 := by
    erw [map_sub, chartAug_point, he, sub_self]
  have h' := read_zero U V a _ h
  erw [map_sub] at h'
  apply sub_eq_zero.mpr
  exact (read_proj U V a 1 x).trans ((sub_eq_zero.mp h').trans (read_point U V a 1 j v))

end Masullo.Complete.Crystals.PDFrame
