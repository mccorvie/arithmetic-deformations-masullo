module

public import Masullo.GeneralBases.Sec4_Contraction
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Exterior
import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.DeRhamExterior
import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.PolynomialMonomialDifferential
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Coefficientwise contraction for the localized column, Complete Proposition I.1.7.1.4. -/

public section
noncomputable section
namespace Masullo.ADII.ToricPresentation.LocalizedColumn

open CategoryTheory

section

open Crystalline PDPoly.DeRham

/-- The coefficient of the indicated coordinate in the universal PD differential. -/
def pdPartial {B : Type} [CommRing B] (m : ℕ) (i : Fin m) :
    PDPoly B m →+ PDPoly B m :=
  ((exists_coordinateBasis B m).choose.coord i).toAddMonoidHom.comp
    (AddMonoidHom.mk' (dividedPowerDifferential (A := B) (PDPoly.gamma B m))
      (dividedPowerDifferential_add _))


private theorem pdPartial_var {B : Type} [CommRing B] {m : ℕ} (i j : Fin m) :
    pdPartial m i (PDPoly.X B m j) = if j = i then 1 else 0 := by
  change (exists_coordinateBasis B m).choose.coord i (dividedPowerDifferential (A := B) (PDPoly.gamma B m) (PDPoly.X B m j)) = _
  rw [← (exists_coordinateBasis B m).choose_spec j, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]


private theorem pdPartial_mul {B : Type} [CommRing B] {m : ℕ} (i : Fin m) (x y : PDPoly B m) :
    pdPartial m i (x*y) = x * pdPartial m i y + y * pdPartial m i x := by
  simp only [pdPartial, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe,
    dividedPowerDifferential_mul, map_add, map_smul, smul_eq_mul]

private theorem pdPartial_base {B : Type} [CommRing B] {m : ℕ} (i : Fin m) (z : B) :
    pdPartial m i (algebraMap B (PDPoly B m) z) = 0 := by
  simp only [pdPartial, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
    dividedPowerDifferential, Derivation.map_algebraMap, map_zero]

section
open PDPoly
variable (R : Type) [CommRing R] (d : ℕ)

private theorem differential_basis (a : Fin d →₀ ℕ) :
    dividedPowerDifferential (A := R) (gamma R d) (basis R d a) =
      ∑ i ∈ a.support, basis R d (a - Finsupp.single i 1) •
        dividedPowerDifferential (A := R) (gamma R d) (X R d i) := by
  let p (i : Fin d) := (gamma R d).dpow (a i) (X R d i)
  let dx (i : Fin d) := dividedPowerDifferential (A := R) (gamma R d) (X R d i)
  rw [PDPoly.basis_apply, DividedPowerPolynomial.dividedPowerDifferential_finsetProd]
  change (∑ i ∈ Finset.univ, (∏ j ∈ Finset.univ.erase i, p j) •
    dividedPowerDifferential (A := R) (gamma R d) (p i)) =
    ∑ i ∈ a.support, basis R d (a - Finsupp.single i 1) • dx i
  rw [← Finset.sum_subset (Finset.subset_univ a.support) (f := fun i ↦
    (∏ j ∈ Finset.univ.erase i, p j) • dividedPowerDifferential (A := R) (gamma R d) (p i))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi₀ := Finsupp.mem_support_iff.mp hi
    have hi₁ : a i - 1 + 1 = a i := by omega
    have hdp : dividedPowerDifferential (A := R) (gamma R d) (p i) =
        (gamma R d).dpow (a i - 1) (X R d i) • dx i := by
      have hd := dividedPowerDifferential_dpow (A := R) (gamma R d)
        ⟨X R d i, X_mem_augIdeal R d i⟩ (a i - 1)
      rw [hi₁] at hd
      exact hd
    rw [hdp, smul_smul, mul_comm]
    congr 1
    let p' (j : Fin d) := (gamma R d).dpow ((a - Finsupp.single i 1 : Fin d →₀ ℕ) j) (X R d j)
    have hp'i : p' i = (gamma R d).dpow (a i - 1) (X R d i) := by
      simp only [p', Finsupp.tsub_apply, Finsupp.single_eq_same]
    have hp'j : (∏ j ∈ Finset.univ.erase i, p j) = ∏ j ∈ Finset.univ.erase i, p' j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [p, p', Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, tsub_zero]
    rw [← hp'i, hp'j, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (PDPoly.basis_apply R d (a - Finsupp.single i 1)).symm
  · intro i _ hi
    have hi₀ := Finsupp.notMem_support_iff.mp hi
    have hp : p i = 1 := by
      dsimp only [p]
      rw [hi₀, (gamma R d).dpow_zero (X_mem_augIdeal R d i)]
    rw [hp, dividedPowerDifferential_one, smul_zero]


/-- Coordinate differentiation lowers the corresponding divided power exponent by one. -/
private theorem pdPartial_basis (i : Fin d) (ν : Fin d →₀ ℕ) :
    pdPartial d i (PDPoly.basis R d ν) =
      if ν i = 0 then 0 else PDPoly.basis R d (ν - Finsupp.single i 1) := by
  change (exists_coordinateBasis R d).choose.coord i
    (dividedPowerDifferential (A := R) (PDPoly.gamma R d) (PDPoly.basis R d ν)) = _
  rw [differential_basis, map_sum]
  have h (j : Fin d) :
      (exists_coordinateBasis R d).choose.coord i
        (PDPoly.basis R d (ν - Finsupp.single j 1) •
          dividedPowerDifferential (A := R) (PDPoly.gamma R d) (PDPoly.X R d j)) =
        if j = i then PDPoly.basis R d (ν - Finsupp.single j 1) else 0 := by
    rw [map_smul, ← (exists_coordinateBasis R d).choose_spec j,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split <;> simp only [mul_one, mul_zero]
  simp only [h, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  by_cases hv : ν i = 0
  · rw [ite_eq_right (fun h : ν i ≠ 0 => h hv), ite_eq_left hv]
  · rw [ite_eq_left hv, ite_eq_right hv]

/-- Coordinate differentiation is linear over the coefficient algebra. -/
private theorem pdPartial_smul (i : Fin d) (c : R) (x : PDPoly R d) :
    pdPartial d i (c • x) = c • pdPartial d i x := by
  rw [Algebra.smul_def, Algebra.smul_def, pdPartial_mul, pdPartial_base, mul_zero, add_zero]

/-- The constant divided monomial is one. -/
private theorem pdBasis_zero : PDPoly.basis R d 0 = 1 := by
  rw [PDPoly.basis_apply]
  simp only [Finsupp.zero_apply, (PDPoly.gamma R d).dpow_zero (PDPoly.X_mem_augIdeal R d _),
    Finset.prod_const_one]

end

section

variable (B : Type) [CommRing B] (m : ℕ)
local notation "W" => PDPoly B m
local notation "γ" => PDPoly.gamma B m
local notation "Ω(" n ")" => dividedPowerDifferentialForms (A := B) (PDPoly.gamma B m) n
local notation "d₀" => dividedPowerDifferential (A := B) (PDPoly.gamma B m)

private def wedgeCoordinates (n : ℕ) : Ω(n) ≃ₗ[W] ((Fin n ↪o Fin m) → W) :=
  ((wedgeBasis B m n).reindex Set.powersetCard.ofFinEmbEquiv.symm).equivFun

private theorem wedgeCoordinates_multi (n : ℕ) (v : Fin n → dividedPowerDifferentials (A := B) γ)
    (I : Fin n ↪o Fin m) :
    wedgeCoordinates B m n (exteriorPower.ιMulti W n v) I =
      (Matrix.of fun j k => (exists_coordinateBasis B m).choose.coord (I k) (v j)).det := by
  simp only [wedgeCoordinates, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
    wedgeBasis, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, Equiv.symm_symm,
    Equiv.symm_apply_apply]

private def coordMinor {n : ℕ} (v : Fin n → Fin m) (I : Fin n ↪o Fin m) : ℤ :=
  (Matrix.of fun j k => if v j = I k then (1 : ℤ) else 0).det

private theorem coordMinor_cast {n : ℕ} (v : Fin n → Fin m) (I : Fin n ↪o Fin m) :
    (coordMinor m v I : W) =
      (Matrix.of fun j k => (exists_coordinateBasis B m).choose.coord (I k) (d₀ (PDPoly.X B m (v j)))).det := by
  change (Int.castRingHom W) (Matrix.det _) = _
  rw [RingHom.map_det]
  congr 1
  ext j k
  change (Int.castRingHom W) (if v j = I k then 1 else 0) = pdPartial m (I k) (PDPoly.X B m (v j))
  rw [pdPartial_var]
  split <;> simp

private theorem coords_generator (n : ℕ) (f : W) (v : Fin n → Fin m) (I : Fin n ↪o Fin m) :
    wedgeCoordinates B m n (f • exteriorPower.ιMulti W n (fun j => d₀ (PDPoly.X B m (v j)))) I =
      (coordMinor m v I) • f := by
  rw [map_smul, Pi.smul_apply, wedgeCoordinates_multi, ← coordMinor_cast, zsmul_eq_mul, smul_eq_mul, mul_comm]

-- Expanding the wedge determinant along its first row deletes the j-th column with sign (−1)^j.
private theorem coords_generator_d (n : ℕ) (f : W) (v : Fin n → Fin m) (I : Fin (n+1) ↪o Fin m) :
    let ω := f • exteriorPower.ιMulti W n (fun j => d₀ (PDPoly.X B m (v j)))
    wedgeCoordinates B m (n+1) (dividedPowerDeRham (A := B) γ n ω) I =
      ∑ j : Fin (n+1), ((-1 : ℤ)^j.val) •
        pdPartial m (I j) (wedgeCoordinates B m n ω (j.succAboveOrderEmb.trans I)) := by
  dsimp only
  let t : Fin (n+1) → W := Fin.cons f (fun j => PDPoly.X B m (v j))
  have hd := dividedPowerDeRham_generator (A := B) γ n t
  simp only [t, Fin.cons_zero, Fin.cons_succ] at hd
  rw [hd, wedgeCoordinates_multi, Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [coords_generator, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  change (-1 : W)^j.val * pdPartial m (I j) f * _ = _
  rw [mul_assoc, mul_comm (pdPartial m (I j) f), coordMinor_cast B m]
  rfl

private theorem coords_d (n : ℕ) (ω : Ω(n)) (I : Fin (n+1) ↪o Fin m) :
    wedgeCoordinates B m (n+1) (dividedPowerDeRham (A := B) γ n ω) I =
      ∑ j : Fin (n+1), ((-1 : ℤ)^j.val) •
        pdPartial m (I j) (wedgeCoordinates B m n ω (j.succAboveOrderEmb.trans I)) := by
  classical
  let b := wedgeBasis B m n
  conv => lhs; rw [← b.sum_repr ω]
  conv => rhs; rw [← b.sum_repr ω]
  change wedgeCoordinates B m (n+1) (dividedPowerDeRhamHom (A := B) γ n _) I = _
  simp only [map_sum, Finset.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  let v := Set.powersetCard.ofFinEmbEquiv.symm s
  have hb : b s = exteriorPower.ιMulti W n (fun j => d₀ (PDPoly.X B m (v j))) := by
    change (wedgeBasis B m n) s = _
    rw [wedgeBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    congr 1
    funext j
    exact (exists_coordinateBasis B m).choose_spec _
  rw [hb]
  exact coords_generator_d B m n _ v I


private theorem coords_zero (ω : Ω(0)) (I : Fin 0 ↪o Fin m) :
    wedgeCoordinates B m 0 ω I =
      exteriorPower.zeroEquiv W (dividedPowerDifferentials (A := B) γ) ω := by
  let E := exteriorPower.zeroEquiv W (dividedPowerDifferentials (A := B) γ)
  let v : Fin 0 → dividedPowerDifferentials (A := B) γ := Fin.elim0
  have hw : E ω • exteriorPower.ιMulti W 0 v = ω := E.injective (by
    rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one])
  conv => lhs; rw [← hw, map_smul, Pi.smul_apply, wedgeCoordinates_multi, Matrix.det_isEmpty,
    smul_eq_mul, mul_one]

private def pdCoordinates (n : ℕ) :
    RestrictScalars B W (Ω(n)) ≃+ ((Fin n ↪o Fin m) → W) :=
  (RestrictScalars.addEquiv B W (Ω(n))).trans (wedgeCoordinates B m n).toAddEquiv

private theorem pdCoordinates_d (n : ℕ) (ω : RestrictScalars B W (Ω(n))) (I : Fin (n+1) ↪o Fin m) :
    pdCoordinates B m (n+1) ((complex B m).differential n ω) I =
      ∑ j : Fin (n+1), ((-1 : ℤ)^j.val) •
        pdPartial m (I j) (pdCoordinates B m n ω (j.succAboveOrderEmb.trans I)) :=
  coords_d B m n (RestrictScalars.addEquiv B W (Ω(n)) ω) I

private theorem pdClosed_zero (x : (Fin 0 ↪o Fin m) → W)
    (hx : ∀ I : Fin 1 ↪o Fin m, (∑ j : Fin 1, ((-1 : ℤ)^j.val) •
      pdPartial m (I j) (x (j.succAboveOrderEmb.trans I))) = 0) :
    ∃ b : B, ∀ I, x I = algebraMap B W b := by
  let E := pdCoordinates B m 0
  let ω := E.symm x
  have hd : (complex B m).differential 0 ω = 0 := by
    apply (pdCoordinates B m 1).injective
    rw [map_zero]
    funext I
    rw [pdCoordinates_d]
    have he : pdCoordinates B m 0 ω = x := E.apply_symm_apply x
    rw [he]
    exact hx I
  let z := exteriorPower.zeroEquiv W (dividedPowerDifferentials (A := B) γ)
  let f := z (RestrictScalars.addEquiv B W (Ω(0)) ω)
  have hh := homotopy_differential_zero B m f
  dsimp only at hh
  have hw : (RestrictScalars.addEquiv B W (Ω(0))).symm (z.symm f) = ω := by
    rw [show z.symm f = RestrictScalars.addEquiv B W (Ω(0)) ω from z.symm_apply_apply _,
      AddEquiv.symm_apply_apply]
  change z (RestrictScalars.addEquiv B W (Ω(0))
    (homotopy B m 0 ((complex B m).differential 0
      ((RestrictScalars.addEquiv B W (Ω(0))).symm (z.symm f))))) =
      f - algebraMap B W ((PDPoly.basis B m).repr f 0) at hh
  rw [hw, hd, map_zero, map_zero, map_zero] at hh
  refine ⟨(PDPoly.basis B m).repr f 0, fun I => ?_⟩
  have he : E ω = x := E.apply_symm_apply x
  rw [← he]
  exact (coords_zero B m _ I).trans (sub_eq_zero.mp hh.symm)

private theorem pdClosed_succ (n : ℕ) (x : (Fin (n+1) ↪o Fin m) → W)
    (hx : ∀ I : Fin (n+2) ↪o Fin m, (∑ j : Fin (n+2), ((-1 : ℤ)^j.val) •
      pdPartial m (I j) (x (j.succAboveOrderEmb.trans I))) = 0) :
    ∃ y : (Fin n ↪o Fin m) → W, ∀ I, (∑ j : Fin (n+1), ((-1 : ℤ)^j.val) •
      pdPartial m (I j) (y (j.succAboveOrderEmb.trans I))) = x I := by
  let E := pdCoordinates B m (n+1)
  let ω := E.symm x
  have hd : (complex B m).differential (n+1) ω = 0 := by
    apply (pdCoordinates B m (n+2)).injective
    rw [map_zero]
    funext I
    rw [pdCoordinates_d]
    have he : pdCoordinates B m (n+1) ω = x := E.apply_symm_apply x
    rw [he]
    exact hx I
  have hh := differential_homotopy_add_homotopy_differential B m n ω
  rw [hd, map_zero, add_zero] at hh
  refine ⟨pdCoordinates B m n (homotopy B m n ω), fun I => ?_⟩
  rw [← pdCoordinates_d, hh]
  exact congrFun (E.apply_symm_apply x) I

private theorem pdBase_injective :
    Function.Injective (algebraMap B W) := by
  intro x y h
  have hz : PDPoly.basis B m 0 = (1 : W) := pdBasis_zero B m
  have hf (x : B) : (PDPoly.basis B m).repr (algebraMap B W x) 0 = x := by
    have hx : algebraMap B W x = x • (1 : W) := by rw [Algebra.smul_def, mul_one]
    rw [hx, ← hz, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  exact (hf x).symm.trans ((congrArg (fun z => (PDPoly.basis B m).repr z 0) h).trans (hf y))

end

end

section

open Crystalline
open CategoryTheory

/-- A complex with the divided power polynomial differential is exact over the old coefficients. -/
theorem quasiIso_of_pdCoordinates {T B : Type} [CommRing T] [CommRing B]
    {m : ℕ} {M : ModuleCat.{0} T} {K : CochainComplex (ModuleCat.{0} T) ℕ}
    (f : (CochainComplex.single₀ (ModuleCat T)).obj M ⟶ K)
    (old : M ≃+ B) (E : ∀ n, K.X n ≃+ ((Fin n ↪o Fin m) → PDPoly B m))
    (h₀ : ∀ x I, E 0 (f.f 0 x) I = algebraMap B (PDPoly B m) (old x))
    (hd : ∀ n x (I : Fin (n+1) ↪o Fin m),
      E (n+1) (K.d n (n+1) x) I = ∑ j : Fin (n+1), ((-1 : ℤ)^j.val) •
        pdPartial m (I j) (E n x (j.succAboveOrderEmb.trans I))) :
    QuasiIso f := by
  apply (Scholze.RelativeTotal.Framed.augmented_iff f).mpr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have hz (I : Fin 1 ↪o Fin m) : (∑ j : Fin 1, ((-1 : ℤ)^j.val) •
        pdPartial m (I j) (E 0 x (j.succAboveOrderEmb.trans I))) = 0 := by
      rw [← hd, hx, map_zero]
      rfl
    obtain ⟨b, hb⟩ := pdClosed_zero B m (E 0 x) hz
    refine ⟨old.symm b, (E 0).injective (funext fun I => ?_)⟩
    exact (h₀ _ I).trans ((congrArg (algebraMap B (PDPoly B m))
      (old.apply_symm_apply b)).trans (hb I).symm)
  · intro x y hxy
    let I : Fin 0 ↪o Fin m := OrderEmbedding.ofStrictMono Fin.elim0 (fun i => i.elim0)
    apply old.injective
    apply pdBase_injective B m
    exact (h₀ x I).symm.trans ((congrArg (fun z => E 0 z I) hxy).trans (h₀ y I))
  · intro n x hx
    have hz (I : Fin (n+2) ↪o Fin m) : (∑ j : Fin (n+2), ((-1 : ℤ)^j.val) •
        pdPartial m (I j) (E (n+1) x (j.succAboveOrderEmb.trans I))) = 0 := by
      rw [← hd, hx, map_zero]
      rfl
    obtain ⟨y, hy⟩ := pdClosed_succ B m n (E (n+1) x) hz
    refine ⟨(E n).symm y, (E (n+1)).injective (funext fun I => ?_)⟩
    rw [hd, (E n).apply_symm_apply]
    exact hy I

end

section

open Scholze.RelativeTotal
open scoped TensorProduct ChangeOfRings

/-- Scalar extension commutes with finite products of a module. -/
def copiesEquiv {A T : Type} [CommRing A] [CommRing T] (r : A →+* T)
    (I : Type) [Fintype I] [DecidableEq I] (M : ModuleCat.{0} A) :
    ((ModuleCat.extendScalars r).obj (ModuleCat.of A (I → M))) ≃ₗ[T]
      (I → (ModuleCat.extendScalars r).obj M) := by
  let : Algebra A T := r.toAlgebra
  exact TensorProduct.piRight A T T (fun _ : I => M)

private theorem tensor_wedge {A T : Type} [CommRing A] [CommRing T] [Algebra A T]
    {e : ℕ} (M : ModuleCat.{0} A) (D : Fin e → (M ⟶ M)) (n : ℕ)
    (x : T ⊗[A] ((Fin n ↪o Fin e) → M)) :
    letI := Classical.decEq (Fin n ↪o Fin e)
    letI := Classical.decEq (Fin (n+1) ↪o Fin e)
    ∀ I : Fin (n+1) ↪o Fin e,
      TensorProduct.piRight A T T (fun _ : Fin (n+1) ↪o Fin e => M)
        (((Framed.wedge D n).hom.baseChange T) x) I =
        ∑ j : Fin (n+1), ((-1 : ℤ)^j.val) •
          ((D (I j)).hom.baseChange T)
            (TensorProduct.piRight A T T (fun _ : Fin n ↪o Fin e => M) x
              (j.succAboveOrderEmb.trans I)) := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul t ω =>
    intro I
    rw [LinearMap.baseChange_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    change t ⊗ₜ[A] (Framed.wedge D n ω I) = _
    rw [Framed.wedge_apply]
    simp only [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearMap.baseChange_tmul]
    exact (map_sum (TensorProduct.mk A T M t) _ _).trans
      (Finset.sum_congr rfl fun j _ => map_zsmul (TensorProduct.mk A T M t) _ _)
  | add x y hx hy =>
    intro I
    simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib, hx, hy]

/-- The finite-product comparison carries an exterior differential to the extended differential. -/
theorem copiesEquiv_wedge {A T : Type} [CommRing A] [CommRing T]
    (r : A →+* T) {e : ℕ} (M : ModuleCat.{0} A) (D : Fin e → (M ⟶ M)) (n : ℕ) (x :
      (ModuleCat.extendScalars r).obj (ModuleCat.of A ((Fin n ↪o Fin e) → M))) :
    letI := Classical.decEq (Fin n ↪o Fin e)
    letI := Classical.decEq (Fin (n+1) ↪o Fin e)
    copiesEquiv r (Fin (n+1) ↪o Fin e) M ((ModuleCat.extendScalars r).map (Framed.wedge D n) x) =
      Framed.wedge (fun i => (ModuleCat.extendScalars r).map (D i)) n
        (copiesEquiv r (Fin n ↪o Fin e) M x) := by
  classical
  let : Algebra A T := r.toAlgebra
  funext I
  have h := tensor_wedge (T := T) M D n x I
  exact h.trans (Framed.wedge_apply (fun i => (ModuleCat.extendScalars r).map (D i)) n
    (copiesEquiv r (Fin n ↪o Fin e) M x) I).symm

private theorem tensor_const {A T : Type} [CommRing A] [CommRing T] [Algebra A T]
    (M N : ModuleCat.{0} A) (u : M ⟶ N) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : T ⊗[A] M) :
    TensorProduct.piRight A T T (fun _ : ι => N)
      ((LinearMap.pi fun _ : ι => u.hom).baseChange T x) =
        fun _ => u.hom.baseChange T x := by
  induction x using TensorProduct.inductionOn with
  | tmul t m =>
    simp only [LinearMap.baseChange_tmul, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul, LinearMap.pi_apply]
  | add x y hx hy => simp only [map_add, hx, hy, Pi.add_def]

/-- The finite-product comparison respects a constant family of coefficient maps. -/
theorem copiesEquiv_const {A T : Type} [CommRing A] [CommRing T]
    (r : A →+* T) (M N : ModuleCat.{0} A) (u : M ⟶ N) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : (ModuleCat.extendScalars r).obj M) :
    copiesEquiv r ι N ((ModuleCat.extendScalars r).map
      (ModuleCat.ofHom (LinearMap.pi fun _ : ι => u.hom)) x) =
        fun _ => (ModuleCat.extendScalars r).map u x := by
  let : Algebra A T := r.toAlgebra
  exact tensor_const (T := T) M N u ι x

end


section

variable {T M ι : Type} [CommRing T] [AddCommGroup M] [Module T M]

private def scaleCoefficientsMap (w : ι → Tˣ) : (ι →₀ M) →ₗ[T] (ι →₀ M) :=
  Finsupp.lsum T fun i => (w i : T) • (Finsupp.lsingle i : M →ₗ[T] ι →₀ M)

private theorem scaleCoefficientsMap_single (w : ι → Tˣ) (i : ι) (x : M) :
    scaleCoefficientsMap w (Finsupp.single i x) = (w i : T) • Finsupp.single i x := by
  rw [scaleCoefficientsMap, Finsupp.lsum_single]
  rfl

private theorem scaleCoefficientsMap_inverse (w : ι → Tˣ) :
    (scaleCoefficientsMap (M := M) w).comp (scaleCoefficientsMap (fun i => (w i)⁻¹)) =
      LinearMap.id := by
  apply Finsupp.lhom_ext
  intro i x
  simp only [LinearMap.comp_apply, scaleCoefficientsMap_single, map_smul, smul_smul,
    LinearMap.id_apply]
  rw [show (↑((w i)⁻¹) : T) * ↑(w i) = 1 from (w i).inv_val, one_smul]

/-- Rescaling every member of a finitely supported basis by a unit is invertible. -/
def scaleCoefficients (w : ι → Tˣ) : (ι →₀ M) ≃ₗ[T] (ι →₀ M) :=
  LinearEquiv.ofLinearMap (scaleCoefficientsMap w) (scaleCoefficientsMap (fun i => (w i)⁻¹))
    (scaleCoefficientsMap_inverse w) (scaleCoefficientsMap_inverse (fun i => (w i)⁻¹))

theorem scaleCoefficients_single (w : ι → Tˣ) (i : ι) (x : M) :
    scaleCoefficients w (Finsupp.single i x) = (w i : T) • Finsupp.single i x :=
  scaleCoefficientsMap_single w i x

end

section

variable {T B : Type} [CommRing T] [CommRing B] {m : ℕ}
  {M N : ModuleCat.{0} T}

/-- A free family of coefficients with ordinary downward shifts is the PD polynomial
module with its coordinate differential. -/
theorem pdModel_of_shift (old : M ≃+ B)
    (E : ((Fin m →₀ ℕ) →₀ M) ≃ₗ[T] N)
    (u : M ⟶ N) (D : Fin m → (N ⟶ N))
    (hzero : ∀ x, E (Finsupp.single 0 x) = u x)
    (hshift : ∀ i (ν : Fin m →₀ ℕ) x, D i (E (Finsupp.single ν x)) =
      if ν i = 0 then 0 else E (Finsupp.single (ν - Finsupp.single i 1) x)) :
    ∃ coeff : N ≃+ PDPoly B m,
      (∀ x, coeff (u x) = algebraMap B (PDPoly B m) (old x)) ∧
      (∀ i x, coeff (D i x) = pdPartial m i (coeff x)) := by
  let coeff := E.symm.toAddEquiv.trans
    ((Finsupp.mapRange.addEquiv old).trans (PDPoly.basis B m).repr.symm.toAddEquiv)
  have h (ν : Fin m →₀ ℕ) (x : M) :
      coeff (E (Finsupp.single ν x)) = old x • PDPoly.basis B m ν := by
    change (PDPoly.basis B m).repr.symm
      (Finsupp.mapRange.addEquiv old (E.symm (E (Finsupp.single ν x)))) = _
    rw [E.symm_apply_apply]
    change (PDPoly.basis B m).repr.symm (Finsupp.mapRange old old.map_zero (Finsupp.single ν x)) = _
    rw [Finsupp.mapRange_single, Module.Basis.repr_symm_single]
  refine ⟨coeff, ?_, ?_⟩
  · intro x
    rw [← hzero, h, pdBasis_zero, Algebra.smul_def, mul_one]
  · intro i x
    obtain ⟨y, rfl⟩ := E.surjective x
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single ν v =>
      rw [hshift, h, pdPartial_smul, pdPartial_basis]
      split
      · rw [map_zero, smul_zero]
      · exact h _ _

end


section

open scoped TensorProduct

/-- An equality of weighted operators remains valid after extension of scalars,
with each weight sent through the scalar homomorphism. -/
theorem extendScalars_weighted {A T : Type} [CommRing A] [CommRing T]
    (r : A →+* T) {M N : ModuleCat.{0} A} (v v' : M ⟶ N) (D : N ⟶ N) (c c' : A)
    (h : ∀ x, c • D (v x) = c' • v' x)
    (x : (ModuleCat.extendScalars r).obj M) :
    r c • (ModuleCat.extendScalars r).map D ((ModuleCat.extendScalars r).map v x) =
      r c' • (ModuleCat.extendScalars r).map v' x := by
  let : Algebra A T := r.toAlgebra
  have hL : c • D.hom.comp v.hom = c' • v'.hom := LinearMap.ext h
  have hb := congrArg (LinearMap.baseChange T) hL
  rw [LinearMap.baseChange_smul, LinearMap.baseChange_smul, LinearMap.baseChange_comp] at hb
  have he := LinearMap.congr_fun hb x
  change c • (D.hom.baseChange T) ((v.hom.baseChange T) x) =
    c' • (v'.hom.baseChange T) x at he
  rw [← algebraMap_smul T c, ← algebraMap_smul T c'] at he
  exact he

end

end Masullo.ADII.ToricPresentation.LocalizedColumn
