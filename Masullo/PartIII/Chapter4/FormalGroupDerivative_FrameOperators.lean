module

public import Masullo.PartIII.Chapter4.FormalGroupDerivative_KoszulWeights
public import Masullo.PartIII.Chapter4.FormalGroupDerivative_RationalGauge
import Masullo.PartIII.Chapter4.FormalGroupDerivative_FrameOperators_Imports

/-! Binomial evaluation on the completed coefficient module of a frame,
Complete (III.4.1.2.2–4), pp. 305–306. -/

noncomputable section
namespace Masullo.ADIII.FormalGroupDerivativeAux
open CategoryTheory NumberField
open scoped Pointwise

universe u
variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {R : Type u} [CommRing R] [Algebra (𝓞 H) R]
    {d : ℕ} {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)

local notation "OB" => 𝓞 H
local notation "PS" => PowerSeries (𝓞 H)
local notation "V" => ModuleCat.of (PowerSeries (𝓞 H)) (PowerSeries R)
local notation "param" => PowerSeries.X (R := 𝓞 H)

private def singleOp (L : Module.End OB R) : (V) ⟶ (V) :=
  convolutionHom (fun n ↦ if n = 0 then L else 0)

private theorem singleOp_coeff (L : Module.End OB R) (x : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (singleOp L x) = L (PowerSeries.coeff n x) := by
  rw [singleOp, convolutionHom_coeff, Finset.sum_eq_single 0]
  · rw [ite_eq_left rfl, Nat.sub_zero]
  · intro m _ hm
    rw [ite_eq_right hm, LinearMap.zero_apply]
  · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.succ_pos n))).elim

private def rawOp (i : Fin d) (j k : ℕ) : Module.End OB R :=
  f (MvPolynomial.X i)^j • (((PowerSeries.coeff k).restrictScalars OB).comp
    (t.lift i).toLinearMap)

/-- The coefficientwise operator `xᵢʲ ∂ᵢ^[k]` in a frame. On the diagonal these
operators form the binomial system for the Euler operator. -/
private def W (i : Fin d) (j k : ℕ) : (V) ⟶ (V) := singleOp (rawOp t i j k)

private theorem W_coeff (i : Fin d) (j k : ℕ) (x : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (W t i j k x) = f (MvPolynomial.X i)^j *
      PowerSeries.coeff k (t.lift i (PowerSeries.coeff n x)) := by
  rw [W,singleOp_coeff]
  rfl

private theorem W_mul (i : Fin d) (x : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (W t i 1 0 x) = f (MvPolynomial.X i) * PowerSeries.coeff n x := by
  rw [W_coeff, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, t.origin]

private theorem W_zero (i : Fin d) : W t i 0 0 = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (W t i 0 0 x) = PowerSeries.coeff n x
  rw [W_coeff,pow_zero,one_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply,t.origin]

private theorem W_commute {i j : Fin d} (he : i ≠ j) (a b r s : ℕ) :
    W t i a r ≫ W t j b s = W t j b s ≫ W t i a r := by
  have hm {v w : Fin d} (hvw : v ≠ w) (n l : ℕ) (x : R) :
      PowerSeries.coeff n (t.lift v (f (MvPolynomial.X w)^l * x)) =
        f (MvPolynomial.X w)^l * PowerSeries.coeff n (t.lift v x) := by
    simpa only [map_one,one_mul] using taylor_coeff_mul_weight t hvw n l 1 x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (W t j b s (W t i a r x)) =
    PowerSeries.coeff n (W t i a r (W t j b s x))
  rw [W_coeff,W_coeff,W_coeff,W_coeff,hm he,hm he.symm,taylor_coeff_commute t i j,
    mul_left_comm]

private theorem W_factor (i : Fin d) (n : ℕ) :
    W t i (n+1) (n+1) = W t i n (n+1) ≫ W t i 1 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply PowerSeries.ext
  intro k
  change PowerSeries.coeff k (W t i (n+1) (n+1) x) =
    PowerSeries.coeff k (W t i 1 0 (W t i n (n+1) x))
  rw [W_coeff,W_mul,W_coeff,pow_succ',mul_assoc]

private theorem lift_mul (i : Fin d) (a : R) (n : ℕ) :
    PowerSeries.coeff (n+1) (t.lift i (f (MvPolynomial.X i)*a)) =
      f (MvPolynomial.X i) * PowerSeries.coeff (n+1) (t.lift i a) +
        PowerSeries.coeff n (t.lift i a) := by
  rw [map_mul,t.shift,ite_eq_left rfl,add_mul,map_add,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul]

private theorem W_shift (i : Fin d) (n : ℕ) :
    W t i 1 0 ≫ W t i (n+1) (n+1) =
      (W t i (n+1) (n+1) + W t i n n) ≫ W t i 1 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply PowerSeries.ext
  intro k
  change PowerSeries.coeff k (W t i (n+1) (n+1) (W t i 1 0 x)) =
    PowerSeries.coeff k (W t i 1 0 (W t i (n+1) (n+1) x + W t i n n x))
  rw [W_coeff,W_mul,lift_mul,W_mul,map_add,W_coeff,W_coeff,pow_succ']
  ring

private theorem W_step (i : Fin d) (n : ℕ) :
    W t i 1 1 ≫ W t i n n = ((n+1 : ℕ) : PS) • W t i (n+1) (n+1) + (n : PS) • W t i n n := by
  cases n with
  | zero => rw [W_zero,Nat.cast_zero,zero_smul,add_zero,Category.comp_id,Nat.cast_one,one_smul]
  | succ n =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply PowerSeries.ext
    intro k
    change PowerSeries.coeff k (W t i (n+1) (n+1) (W t i 1 1 x)) =
      PowerSeries.coeff k (((n+1+1 : ℕ) : PS) • W t i (n+1+1) (n+1+1) x +
        ((n+1 : ℕ) : PS) • W t i (n+1) (n+1) x)
    rw [W_coeff,W_coeff,pow_one,lift_mul,taylorCoeff_after_first,taylorCoeff_after_first,
      map_add,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_nsmul,map_nsmul,W_coeff,W_coeff,
      nsmul_eq_mul,nsmul_eq_mul]
    push_cast
    ring

private theorem directionTaylor_eq (i : Fin d) (j r : ℕ) :
    directionTaylor M t i j r = PowerSeries.C (M.newtonCoeff j r) • W t i (r-1) (r-1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply PowerSeries.ext
  intro k
  change PowerSeries.coeff k (directionTaylor M t i j r x) = PowerSeries.coeff k
    (PowerSeries.map (algebraMap OB R) (PowerSeries.C (M.newtonCoeff j r)) * W t i (r-1) (r-1) x)
  rw [directionTaylor_coeff,PowerSeries.map_C,PowerSeries.coeff_C_mul,W_coeff,mul_assoc]

private def D (i : Fin d) : (V) ⟶ (V) :=
  ModuleCat.ofHom ((M.exists_framedLinear t).choose i)

private def newtonOp (i : Fin d) (j : ℕ) : Module.End OB R :=
  ∑ r ∈ Finset.Icc 1 (j+1), M.newtonCoeff j r • rawOp t i r r

private theorem newtonOp_apply (i : Fin d) (j : ℕ) (a : R) :
    newtonOp M t i j a =
      ∑ r ∈ Finset.Icc 1 (j+1), algebraMap OB R (M.newtonCoeff j r) *
        f (MvPolynomial.X i)^r * PowerSeries.coeff r (t.lift i a) := by
  rw [newtonOp,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [LinearMap.smul_apply,Algebra.smul_def,mul_assoc]
  rfl

private theorem single_newtonOp (i : Fin d) (j : ℕ) :
    singleOp (newtonOp M t i j) =
      ∑ r ∈ Finset.Icc 1 (j+1), PowerSeries.C (M.newtonCoeff j r) • W t i r r := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply PowerSeries.ext
  intro n
  rw [ModuleCat.hom_sum,LinearMap.sum_apply,map_sum]
  change PowerSeries.coeff n (singleOp (newtonOp M t i j) x) = _
  rw [singleOp_coeff,newtonOp_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change _ = PowerSeries.coeff n
    (PowerSeries.map (algebraMap OB R) (PowerSeries.C (M.newtonCoeff j r)) * W t i r r x)
  rw [PowerSeries.map_C,PowerSeries.coeff_C_mul,W_coeff,mul_assoc]

private theorem newton_convolution (i : Fin d) :
    D M t i ≫ W t i 1 0 = convolutionHom (newtonOp M t i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply PowerSeries.ext
  intro k
  change PowerSeries.coeff k (W t i 1 0 ((M.exists_framedLinear t).choose i x)) =
    PowerSeries.coeff k (convolutionHom (newtonOp M t i) x)
  rw [W_mul, (M.exists_framedLinear t).choose_spec, IntegralModel.framedDirection,
    PowerSeries.coeff_mk, Finset.mul_sum, convolutionHom_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [newtonOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hl := (Finset.mem_Icc.mp hr).1
  rw [← mul_assoc, mul_left_comm (f (MvPolynomial.X i)), ← pow_succ', Nat.sub_add_cancel hl]

private theorem convolution_step (L : ℕ → Module.End OB R) (m : ℕ) :
    convolutionHom (fun j ↦ L (j+m)) = singleOp (L m) +
      param • convolutionHom (fun j ↦ L (j+(m+1))) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (convolutionHom (fun j ↦ L (j+m)) x) =
    PowerSeries.coeff n (singleOp (L m) x +
      PowerSeries.map (algebraMap OB R) param * convolutionHom (fun j ↦ L (j+(m+1))) x)
  rw [convolutionHom_coeff, map_add, singleOp_coeff, PowerSeries.map_X,mul_comm,
    Finset.sum_range_succ',add_comm]
  simp only [zero_add,Nat.sub_zero]
  congr 1
  cases n with
  | zero =>
    rw [Finset.sum_range_zero,PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul,PowerSeries.constantCoeff_X,mul_zero]
  | succ n =>
    rw [← pow_one (PowerSeries.X (R := R)),PowerSeries.coeff_mul_X_pow,convolutionHom_coeff]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.add_right_comm _ 1 m,Nat.add_assoc]

private theorem convolution_trunc (L : ℕ → Module.End OB R) (n : ℕ) :
    convolutionHom L = (∑ j ∈ Finset.range n, param ^ j • singleOp (L j)) +
      param ^ n • convolutionHom (fun j ↦ L (j+n)) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, pow_zero,one_smul,zero_add]; rfl
  | succ n ih =>
    rw [ih, convolution_step L n, smul_add, ← mul_smul, ← pow_succ, Finset.sum_range_succ,
      add_assoc]

private def weightApprox (n : ℕ) : ℕ → PS :=
  ∑ j ∈ Finset.range n, param ^ j •
    (∑ r ∈ Finset.Icc 1 (j+1), PowerSeries.C (M.newtonCoeff j r) • BinomialSystem.bin (PS) r)

private theorem weightApprox_apply (n x : ℕ) :
    weightApprox M n x =
      ∑ j ∈ Finset.range n, PowerSeries.C
        (PowerSeries.coeff j (M.scalarQuotient (x : 𝓞 F))) * param ^ j := by
  rw [weightApprox,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,mul_comm,
    ((M.newtonInterpolation j).choose_spec.2.2 x).2,map_sum]
  simp only [Pi.smul_apply,BinomialSystem.bin,smul_eq_mul,map_mul,map_natCast]

private theorem weightApprox_mod (p n x : ℕ) :
    M.scalarQuotient (x : 𝓞 F) ≡ weightApprox M n x [SMOD (primeParameterIdeal OB p)^n] := by
  rw [SModEq.sub_mem,weightApprox_apply]
  apply Ideal.pow_right_mono (le_sup_right (a := Ideal.span {(p : PS)})) n
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff]
  intro j hj
  rw [map_sub,map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hj,
    ite_true, sub_self]

variable (p : {p : ℕ // p.Prime})
local notation "C" => primeFunctor (PS) p
local notation "J" => primeParameterIdeal OB (Subtype.val p)

private def op (u : (V) ⟶ (V)) : Module.End (PS) ((C).obj (V)) := ((C).map u).hom

private theorem op_comp (u v : (V) ⟶ (V)) :
    op p (u ≫ v) = op p v * op p u := by
  rw [op,Functor.map_comp]
  rfl

private theorem op_add (u v : (V) ⟶ (V)) :
    op p (u + v) = op p u + op p v := by
  rw [op,Functor.map_add]
  rfl

private theorem op_sum {ι : Type} (s : Finset ι) (u : ι → ((V) ⟶ (V))) :
    op p (∑ i ∈ s, u i) = ∑ i ∈ s, op p (u i) := by
  rw [op,Functor.map_sum, ModuleCat.hom_sum]
  rfl

private theorem op_smul (b : PS) (u : (V) ⟶ (V)) : op p (b • u) = b • op p u := by
  rw [op,Functor.map_smul]
  rfl

private def frameBin (i : Fin d) (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) :
    BinomialSystem (PS) (Module.End (PS) ((C).obj (V))) where
  B n := op p (W t i n n)
  zero := by rw [W_zero,op,CategoryTheory.Functor.map_id]; rfl
  step n := by rw [← op_comp,W_step,op_add,op_smul,op_smul]
  torsionS n hn := by
    apply IsRegular.left
    apply IsRegular.of_ne_zero
    intro he
    have h := congrArg PowerSeries.constantCoeff he
    rw [map_zero, map_natCast] at h
    exact Nat.cast_ne_zero.mpr hn h
  torsion n hn := prime_end_regular param (V) p (series_lattice hR) n hn

/-- Multiplying the deformed derivative by its coordinate gives the value of
`n ↦ [n](h)/h` on the binomial system. Truncate the Newton expansion in `h`
to obtain simultaneous approximations to the function and the operator. -/
private theorem eval_coordinate (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (i : Fin d) :
    (frameBin t p i hR).Eval (J) (fun n ↦ M.scalarQuotient (n : 𝓞 F))
      (op p (W t i 1 0) * op p (D M t i)) := by
  let E := frameBin t p i hR
  apply BinomialSystem.eval_limit
  intro n
  let g (j : ℕ) := singleOp (newtonOp M t i j)
  refine ⟨weightApprox M n, op p (∑ j ∈ Finset.range n, param ^ j • g j), ?_,
    weightApprox_mod M p.val n, ?_⟩
  · rw [weightApprox,op_sum]
    apply BinomialSystem.eval_sum
    intro j
    rw [op_smul,show g j = _ from single_newtonOp M t i j,op_sum]
    apply BinomialSystem.Eval.smul
    apply BinomialSystem.eval_sum
    intro r
    rw [op_smul]
    exact (E.eval_bin (J) r).smul _
  · rw [← op_comp,newton_convolution,convolution_trunc _ n,op_add,op_smul,SModEq.sub_mem,
      add_sub_cancel_left]
    exact Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self param)) _)
      Submodule.mem_top

private def coordinate (i : Fin d) (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) :
    WeightCoordinate (J) (fun n ↦ M.scalarQuotient (n : 𝓞 F)) (op p (D M t i)) where
  E := frameBin t p i hR
  X := op p (W t i 1 0)
  reg := regular_chart_map (f := f) t.etale p i _ (W_mul t i)
  shift j := by
    dsimp only [frameBin]
    rw [← op_comp,W_shift,op_comp,op_add]
  factors j hj := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    refine ⟨op p (W t i n (n+1)),?_⟩
    change op p (W t i _ _) = _ * _
    rw [W_factor,op_comp]
  eval := eval_coordinate M t p hR i

private theorem op_commute {i j : Fin d} (he : i ≠ j) (a b r s : ℕ) :
    op p (W t i a r) * op p (W t j b s) = op p (W t j b s) * op p (W t i a r) := by
  rw [← op_comp,← op_comp,W_commute t he]

private theorem D_commute (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    [IsAdicComplete (J) (Module.End (PS) ((C).obj (V)))]
    {i j : Fin d} (he : i ≠ j) (a r : ℕ) :
    op p (D M t j) * op p (W t i a r) = op p (W t i a r) * op p (D M t j) := by
  let Z := coordinate M t p j hR
  have he' : op p (W t i a r) * (Z.X * op p (D M t j)) =
      Z.X * op p (D M t j) * op p (W t i a r) :=
    Z.eval.commutes (fun n ↦ op_commute t p he a n r n)
  have hx : op p (W t i a r) * Z.X = Z.X * op p (W t i a r) :=
    op_commute t p he a 1 r 0
  apply Z.reg
  change Z.X * _ = Z.X * _
  rw [← mul_assoc, ← he', ← mul_assoc, hx, mul_assoc]

/-- Paper: Complete (III.4.1.2.3–4), pp. 305–306. Construct the
directional projections of the framed complex by evaluating congruence-class
indicators on its divided Taylor operators. -/
public theorem framed_weights (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) :
    ∃ Wt : DirectionalWeights (fun a ↦ M.scalarQuotient ((p.val^a : ℕ) : 𝓞 F))
      (fun i ↦ (C).map (ModuleCat.ofHom ((M.exists_framedLinear t).choose i))),
    ∀ a j r : ℕ, ∀ i : Fin d,
      let q := Wt.proj i a true
      let v := (C).map (directionTaylor M t i j r)
      let b := ((r-1).factorial : PS) * (PowerSeries.C (M.newtonCoeff j r) * (-1) ^ (r-1))
      DivCong ((p.val : PS)^a) (((r-1).factorial : PS) • (q ≫ v)) (b • q) ∧
      DivCong ((p.val : PS)^a) (((r-1).factorial : PS) • (v ≫ q)) (b • q) := by
  have : IsAdicComplete (J) (Module.End (PS) ((C).obj (V))) :=
    prime_end_complete param (V) p (series_lattice hR)
  let L := scalarWeightLaw M p.val p.property
  obtain ⟨Wt,hW⟩ := L.directional (fun i ↦ (C).map (D M t i))
    (fun i ↦ coordinate M t p i hR)
    (fun _ _ he n j ↦ op_commute t p he n j n j)
    (fun _ _ he n ↦ D_commute M t p hR he n n)
    (fun _ _ he ↦ D_commute M t p hR he 1 0)
  refine ⟨Wt,fun a j r i ↦ ?_⟩
  rw [directionTaylor_eq,Functor.map_smul]
  exact hW a (r-1) i (PowerSeries.C (M.newtonCoeff j r))

end Masullo.ADIII.FormalGroupDerivativeAux
