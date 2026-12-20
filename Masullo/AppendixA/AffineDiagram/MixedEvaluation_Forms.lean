module

public import Masullo.AppendixA.AffineDiagram.MixedModule

/-! Complete, Lemma A.4.2.21, pp. 523–524.

Polynomial forms and their inverse Taylor values. We track the sign of
an inclusion of coordinates, prove the needed torsion-freeness statements and
assemble a product of evaluations by clearing the finitely many denominators.
-/

noncomputable section
namespace Masullo.ADI.AffineDiagram.MixedProof
open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section
variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y)

private theorem aug_block (σ : Str) (hσ : SpecialNonempty (last.obj σ))
    (i : Fin (σ.len+1)) (j : Fin (posVars Ch σ hσ i)) :
    aug Ch σ hσ (MvPolynomial.X (blockEmb Ch σ hσ i j)) =
      toAlg (σ.arr.map (homOfLE (Fin.le_last i))) ((posPres Ch σ hσ i).data.ε (MvPolynomial.X j)) := by
  rw [blockEmb_apply]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  exact congrArg (fun a : (Σ i, Fin (posVars Ch σ hσ i)) ↦
    toAlg (σ.arr.map (homOfLE (Fin.le_last a.1)))
      ((posPres Ch σ hσ a.1).data.ε (MvPolynomial.X a.2)))
    (Equiv.symm_apply_apply finSigmaFinEquiv ⟨i, j⟩)

private theorem aug_tgt (hy : SpecialNonempty Y) (j : Fin (Ch.dim Y)) :
    aug Ch (ofHom f) hy (MvPolynomial.X (tgtVar Ch f hy j)) =
      (Ch.chart Y).map (MvPolynomial.X j) := by
  let σ := ofHom f
  let hσ : SpecialNonempty (last.obj σ) := hy
  let i := Fin.last σ.len
  let T := posPres Ch σ hσ i
  let j' : Fin (Ch.dim (σ.arr.obj i)) := j
  change aug Ch σ hσ (MvPolynomial.X (blockEmb Ch σ hσ i (T.coord j'))) = _
  have he := aug_block Ch σ hσ i (T.coord j')
  have hh : (homOfLE (Fin.le_last i) : i ⟶ Fin.last σ.len) = 𝟙 (Fin.last σ.len) :=
    Subsingleton.elim _ _
  rw [hh, σ.arr.map_id, toAlg_id] at he
  refine he.trans ?_
  change T.data.ε (MvPolynomial.X (T.coord j')) = _
  have ht := AlgHom.congr_fun T.extendsChart (MvPolynomial.X j')
  rw [AlgHom.comp_apply, MvPolynomial.rename_X] at ht
  exact ht

private theorem aug_src (hy : SpecialNonempty Y) (j : Fin (Ch.dim X)) :
    aug Ch (ofHom f) hy (MvPolynomial.X (srcVar Ch f hy j)) =
      (toAlg f) ((Ch.chart X).map (MvPolynomial.X j)) := by
  let σ := ofHom f
  let hσ : SpecialNonempty (last.obj σ) := hy
  let i : Fin (σ.len+1) := 0
  let T := posPres Ch σ hσ i
  let j' : Fin (Ch.dim (σ.arr.obj i)) := j
  change aug Ch σ hσ (MvPolynomial.X (blockEmb Ch σ hσ i (T.coord j'))) = _
  have he := aug_block Ch σ hσ i (T.coord j')
  refine he.trans ?_
  have ht := AlgHom.congr_fun T.extendsChart (MvPolynomial.X j')
  rw [AlgHom.comp_apply, MvPolynomial.rename_X] at ht
  exact congrArg (toAlg f) ht

private theorem append_dir {n u a d : ℕ} {W : Type*}
    (coord : Fin d ↪ Fin u)
    (aux : Fin a ≃ {j : Fin u // j ∉ Set.range coord})
    (tgt : Fin d → Fin n) (F : Fin n → W) (G : Fin u → W)
    (hF : ∀ j, F (tgt j) = G (coord j)) (j : Fin u) :
    Fin.append F (fun i ↦ G (aux i).val)
      (if hj : j ∈ Set.range coord then Fin.castAdd a (tgt hj.choose)
       else Fin.natAdd n (aux.symm ⟨j,hj⟩)) = G j := by
  classical
  split
  · rename_i hj
    rw [Fin.append_left, hF, hj.choose_spec]
  · rw [Fin.append_right, Equiv.apply_symm_apply]

public theorem mix_aug_dir (hy : SpecialNonempty Y)
    (U : FramedPresentation (Ch.chart Y)) (j : Fin U.vars) :
    let n := vars Ch (ofHom f) hy + U.data.arity
    let ε : P[n] →ₐ[S] Y.ring := MvPolynomial.aeval
      (Fin.append (fun k ↦ aug Ch (ofHom f) hy (MvPolynomial.X k))
        (fun i ↦ U.data.ε (MvPolynomial.X (U.auxiliary i).val)))
    ε (MvPolynomial.X (mixDir Ch f hy U j)) = U.data.ε (MvPolynomial.X j) := by
  intro n ε
  let σ := ofHom f
  let hσ : SpecialNonempty (last.obj σ) := hy
  let a : Fin (vars Ch σ hσ) → Y.ring := fun k ↦ aug Ch σ hσ (MvPolynomial.X k)
  let b : Fin U.vars → Y.ring := fun k ↦ U.data.ε (MvPolynomial.X k)
  have hF (c : Fin (Ch.dim Y)) : a (tgtVar Ch f hy c) = b (U.coord c) := by
    have hU := AlgHom.congr_fun U.extendsChart (MvPolynomial.X c)
    rw [AlgHom.comp_apply, MvPolynomial.rename_X] at hU
    exact (aug_tgt Ch f hy c).trans hU.symm
  exact (MvPolynomial.aeval_X _ _).trans
    (append_dir U.coord U.auxiliary (tgtVar Ch f hy) a b hF j)

public theorem mix_aug_pairs (hy : SpecialNonempty Y)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (c : Fin (Ch.dim X)) :
    let n := vars Ch (ofHom f) hy + U.data.arity
    let ε : P[n] →ₐ[S] Y.ring := MvPolynomial.aeval
      (Fin.append (fun k ↦ aug Ch (ofHom f) hy (MvPolynomial.X k))
        (fun i ↦ U.data.ε (MvPolynomial.X (U.auxiliary i).val)))
    ε (MvPolynomial.X (mixDir Ch f hy U (l.vars (T.coord c)))) =
      ε (MvPolynomial.X (Fin.castAdd U.data.arity (srcVar Ch f hy c))) := by
  intro n ε
  rw [mix_aug_dir]
  have he := AlgHom.congr_fun l.over (MvPolynomial.X (T.coord c))
  rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X] at he
  rw [he]
  have ht := AlgHom.congr_fun T.extendsChart (MvPolynomial.X c)
  rw [AlgHom.comp_apply, MvPolynomial.rename_X] at ht
  rw [ht]
  dsimp only [ε]
  rw [MvPolynomial.aeval_X]
  let σ := ofHom f
  let hσ : SpecialNonempty (last.obj σ) := hy
  let a : Fin (vars Ch σ hσ) → Y.ring := fun k ↦ aug Ch σ hσ (MvPolynomial.X k)
  let b : Fin U.data.arity → Y.ring := fun i ↦ U.data.ε (MvPolynomial.X (U.auxiliary i).val)
  let k : Fin (vars Ch σ hσ) := srcVar Ch f hy c
  change _ = Fin.append a b (Fin.castAdd U.data.arity k)
  exact ((Fin.append_left a b k).trans (aug_src Ch f hy c)).symm

end
section
private theorem taylor_const_mul {A : Type} [CommRing A] [Algebra S A]
    (D : Derivation S A A) (x v : A) (m : ℕ) (hv : D v = 0) :
    ∀ w, taylorInv A x D.toLinearMap m (v * w) = v * taylorInv A x D.toLinearMap m w := by
  have hD : Function.Commute D (fun w ↦ v * w) := fun w ↦ by
    rw [D.leibniz, hv, smul_zero, add_zero, smul_eq_mul]
  have hT (w : A) : taylor A x D.toLinearMap m (v*w) = v * taylor A x D.toLinearMap m w := by
    rw [taylor, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [LinearMap.smul_apply, smul_eq_mul, pow_apply_eq_iterate]
    have he := hD.iterate_left a w
    change (D.toLinearMap : A → A)^[a] (v * w) = v * (D.toLinearMap : A → A)^[a] w at he
    rw [he]
    ring
  let T := taylor A x D.toLinearMap m
  have hN : Function.Commute ((1 - T : A →ₗ[S] A) : A → A) (fun w ↦ v*w) := by
    intro w
    change v*w - T (v*w) = v * (w - T w)
    rw [hT, mul_sub]
  intro w
  rw [taylorInv, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [pow_apply_eq_iterate]
  exact hN.iterate_left k w

private theorem taylorSet_const_mul {A : Type} [CommRing A] [Algebra S A]
    {d r : ℕ} (g : Chart S A d) (m : ℕ) (I : Fin r ↪o Fin d) (v : RmLoc A m)
    (hv : ∀ j, ordPartialLoc g m (I j) v = 0) (w : RmLoc A m) :
    taylorSetInv g m I (v*w) = v * taylorSetInv g m I w := by
  let T := List.ofFn fun j ↦ taylorChartInv g m (I j)
  have hT : ∀ F ∈ T, ∀ w, F (v*w) = v * F w := by
    intro F hF w
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hF
    exact taylor_const_mul _ _ _ m (hv j) w
  have hL : ∀ (L : List (RmLoc A m →ₗ[S] RmLoc A m)),
      (∀ F ∈ L, ∀ w, F (v*w) = v * F w) → ∀ w, L.prod (v*w) = v * L.prod w := by
    intro L
    induction L with
    | nil => intro _ w; rfl
    | cons F L ih =>
      intro hF w
      rw [List.prod_cons, mul_apply_eq_comp, mul_apply_eq_comp,
        ih (fun F' hF' ↦ hF F' (List.mem_cons_of_mem _ hF')), hF F List.mem_cons_self]
  exact hL T hT w

private theorem taylor_difference {A : Type} [CommRing A] [Algebra S A]
    {d r : ℕ} (ε : P[d] →ₐ[S] A) (m : ℕ) (I : Fin r ↪o Fin d) (i j : Fin d)
    (hij : ∀ k, I k ≠ i ∧ I k ≠ j) (he : ε (MvPolynomial.X i) = ε (MvPolynomial.X j))
    (n : ℕ) (w : RmLoc P[d] m) :
    let g := Graph.identityChart d
    let x := coordLoc g m i
    let y := coordLoc g m j
    rmLocMap ε m (taylorSetInv g m I ((y^n - x^n)*w)) = 0 ∧
      (0 < n → rmLocMap ε m (taylorSetInv g m I ((∏ a ∈ Finset.range n,
        (y - algebraMap S (RmLoc P[d] m) (Polynomial.X^a) * x))*w)) = 0) := by
  intro g x y
  let ρ := rmLocMap ε m
  have hρ : ρ x = ρ y := by
    simp only [ρ, x, y, coordLoc, rmLocMap_of, rmMap_mk]
    change rmLocOf A m (rmMk A m (ε ((Graph.identityChart d).map (MvPolynomial.X i)))) =
      rmLocOf A m (rmMk A m (ε ((Graph.identityChart d).map (MvPolynomial.X j))))
    rw [Graph.identityChart_map, AlgHom.id_apply, AlgHom.id_apply, he]
  have hx (k : Fin r) : ordPartialLoc g m (I k) x = 0 := by
    change ordPartialLoc g m (I k) (coordLoc g m i) = 0
    rw [ordPartialLoc_coord, ite_eq_right (hij k).1.symm]
  have hy (k : Fin r) : ordPartialLoc g m (I k) y = 0 := by
    change ordPartialLoc g m (I k) (coordLoc g m j) = 0
    rw [ordPartialLoc_coord, ite_eq_right (hij k).2.symm]
  constructor
  · have hv (k : Fin r) : ordPartialLoc g m (I k) (y^n - x^n) = 0 := by
      simp only [map_sub, Derivation.leibniz_pow, hx, hy, smul_zero, sub_self]
    rw [taylorSet_const_mul g m I _ hv, map_mul, map_sub, map_pow, map_pow, hρ, sub_self, zero_mul]
  · intro hn
    let v := ∏ a ∈ Finset.range n, (y - algebraMap S (RmLoc P[d] m) (Polynomial.X^a) * x)
    have hv (k : Fin r) : ordPartialLoc g m (I k) v = 0 := by
      have ht (a : ℕ) : ordPartialLoc g m (I k)
          (y - algebraMap S (RmLoc P[d] m) (Polynomial.X^a) * x) = 0 := by
        simp only [map_sub, Derivation.leibniz, hx, hy, Derivation.map_algebraMap, smul_zero, add_zero, sub_self]
      have hp (N : ℕ) : ordPartialLoc g m (I k)
          (∏ a ∈ Finset.range N, (y - algebraMap S (RmLoc P[d] m) (Polynomial.X^a) * x)) = 0 := by
        induction N with
        | zero => rw [Finset.prod_range_zero, Derivation.map_one_eq_zero]
        | succ N ih => rw [Finset.prod_range_succ, Derivation.leibniz, ih, ht, smul_zero, smul_zero, add_zero]
      exact hp n
    have hz : ρ v = 0 := by
      dsimp only [v]
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hn)
      rw [pow_zero, map_one, one_mul, map_sub, hρ, sub_self]
    change ρ (taylorSetInv g m I (v*w)) = 0
    rw [taylorSet_const_mul g m I v hv, map_mul, hz, zero_mul]
end
open scoped Classical ChangeOfRings
section
@[expose] public def ratUnitWith (m : ℕ) (q : ℚ) :
    𝟭 (CochainComplex (ModuleCat.{0} (Sm m)) ℕ) ⟶ ratCC m where
  app _K :=
    { f := fun _r ↦ ModuleCat.ofHom
        { toFun := fun x ↦ x ⊗ₜ[ℤ] q
          map_add' := fun x y ↦ TensorProduct.add_tmul x y q
          map_smul' := fun c x ↦ (TensorProduct.smul_tmul' c x q).symm }
      comm' := fun _ _ _ ↦ rfl }
  naturality _ _ _ := HomologicalComplex.hom_ext _ _ fun _ ↦ rfl

public theorem clear_ratUnitWith (m : ℕ) (K : CochainComplex (ModuleCat.{0} (Sm m)) ℕ)
    {N : ℕ} (hN : 0 < N) :
    (N : ℤ) • (ratUnitWith m (N : ℚ)⁻¹).app K = ratUnitC m K := by
  ext r x
  change (N : ℤ) • (x ⊗ₜ[ℤ] (N : ℚ)⁻¹) = x ⊗ₜ[ℤ] (1 : ℚ)
  rw [← TensorProduct.tmul_smul, zsmul_eq_mul, Int.cast_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

public theorem tensor_zsmul_injective (M : Type) [AddCommGroup M] {N : ℕ} (hN : 0 < N) :
    Function.Injective ((AddCommGroup.toIntModule (M := M ⊗[ℤ] ℚ)).smul (N : ℤ)) := by
  intro y z hyz
  let c := TensorProduct.comm ℤ M ℚ
  let s : nonZeroDivisors ℤ := ⟨(N : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr hN.ne')⟩
  apply c.injective
  apply IsLocalizedModule.smul_injective (TensorProduct.mk ℤ ℚ M 1) s
  change (N : ℤ) • c y = (N : ℤ) • c z
  rw [← map_smul c, ← map_smul c]
  exact congrArg c ((int_smul_eq_zsmul _ _ _).trans (hyz.trans (int_smul_eq_zsmul _ _ _).symm))

/-- Paper: Complete Lemma A.4.2.21, p. 523, display (A.4.2.39). Use the product of the
finitely many prime powers as a common denominator before rationalizing. -/
public theorem assemble_product (m : ℕ) (Y : AffObj)
    (N : Nat.Primes → CochainComplex (ModuleCat.{0} (Sm m)) ℕ)
    (e : ∀ p, N p ⟶ (ratCC m).obj ((dpFunctor m p).obj Y))
    (he : ∀ p, ∃ (n : ℕ) (u : N p ⟶ (dpFunctor m p).obj Y),
      (m < p.val → n = 0) ∧ (((p.val ^ n : ℕ) : ℤ) • e p = u ≫ ratUnitC m _)) :
    ∃ E : ∏ᶜ N ⟶ wComplex m Y,
      E ≫ piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj Y) = Limits.Pi.map e := by
  classical
  choose n u hn hu using he
  let d (i : ℕ) : ℕ := if hi : i.Prime then i ^ n ⟨i, hi⟩ else 1
  let c := ∏ i ∈ Finset.range (m+1), d i
  have hc : 0 < c := by
    apply Finset.prod_pos
    intro i _
    dsimp only [d]
    split
    · exact pow_pos (Nat.Prime.pos ‹i.Prime›) _
    · exact Nat.one_pos
  have hd (p : Nat.Primes) : p.val ^ n p ∣ c := by
    by_cases hp : p.val ≤ m
    · obtain ⟨p, hp_prime⟩ := p
      have hm : p ∈ Finset.range (m+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hp)
      obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem d hm
      refine ⟨a, ?_⟩
      simpa only [c, d, dite_eq_left hp_prime] using ha
    · rw [hn p (Nat.lt_of_not_ge hp), pow_zero]
      exact one_dvd _
  choose a ha using hd
  let D := fun p : Nat.Primes ↦ (dpFunctor m p).obj Y
  let t : ∀ p, N p ⟶ D p := fun p ↦ ((a p : ℕ) : ℤ) • u p
  have hclear (p : Nat.Primes) : t p ≫ ratUnitC m _ = (c : ℤ) • e p := by
    rw [ha p, Nat.cast_mul, mul_comm, mul_smul, hu p]
    exact Preadditive.zsmul_comp _ _ _
  let unit := ratUnitWith m (c : ℚ)⁻¹
  let E : ∏ᶜ N ⟶ (ratCC m).obj (∏ᶜ D) := Limits.Pi.map (f := N) (g := D) t ≫ unit.app (∏ᶜ D)
  refine ⟨E, ?_⟩
  change E ≫ piComparison (ratCC m) D = Limits.Pi.map (f := N) (g := fun p ↦ (ratCC m).obj (D p)) e
  apply Pi.hom_ext
  intro p
  have hnat : unit.app (∏ᶜ D) ≫ (ratCC m).map (Pi.π D p) =
      Pi.π D p ≫ unit.app (D p) := (unit.naturality (Pi.π D p)).symm
  simp only [E, Category.assoc, piComparison_comp_π, Limits.Pi.map_π, hnat, Limits.Pi.map_π_assoc]
  have hscaled : (c : ℤ) • (Pi.π N p ≫ t p ≫ unit.app (D p)) =
      (c : ℤ) • (Pi.π N p ≫ e p) := by
    calc
      _ = Pi.π N p ≫ t p ≫ ((c : ℤ) • unit.app (D p)) := by simp only [Preadditive.comp_zsmul]
      _ = _ := by rw [clear_ratUnitWith m (D p) hc, hclear, Preadditive.comp_zsmul]
  ext r x
  apply tensor_zsmul_injective ((D p).X r) hc
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hscaled r)) x

end
section IntegralForms

/-- Reduction modulo `hᵐ` is base change from `S` to `S_m`. -/
private theorem rm_pushout (A : Type) [CommRing A] [Algebra S A] (m : ℕ)
    [Algebra A (Rm A m)] [IsScalarTower S A (Rm A m)] [IsScalarTower S (Sm m) (Rm A m)]
    (hA : algebraMap A (Rm A m) = (rmMk A m).toRingHom) :
    Algebra.IsPushout S (Sm m) A (Rm A m) := by
  let I : Ideal S := Ideal.span {h ^ m}
  let J : Ideal A := hIdeal A ^ m
  have hJ : (I • (⊤ : Submodule S A)) = J.restrictScalars S := by
    rw [Ideal.smul_top_eq_map]
    congr 1
    simp only [I, J, hIdeal, Ideal.map_span, Set.image_singleton, map_pow,
      Ideal.span_singleton_pow]
  let e : Sm m ⊗[S] A ≃ₗ[S] Rm A m :=
    (TensorProduct.quotTensorEquivQuotSMul A I).trans
      ((Submodule.quotEquivOfEq _ _ hJ).trans (Submodule.Quotient.restrictScalarsEquiv S J))
  refine ⟨IsBaseChange.of_equiv
    (e.extendScalarsOfSurjective («S» := Sm m) (algebraMap_Sm_surjective m)) (fun x ↦ ?_)⟩
  change e (1 ⊗ₜ x) = algebraMap A (Rm A m) x
  rw [hA]
  change (Submodule.Quotient.restrictScalarsEquiv S J)
    (Submodule.quotEquivOfEq _ _ hJ
      (TensorProduct.quotTensorEquivQuotSMul A I ((1 : S ⧸ I) ⊗ₜ x))) = _
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.quotEquivOfEq_mk,
    Submodule.Quotient.restrictScalarsEquiv_mk]
  rfl

/-- The exterior powers of differentials at precision `hᵐ` are torsion-free over `ℤ`. -/
public theorem forms_torsionFree (A : AffObj) (m r : ℕ) :
    Module.IsTorsionFree ℤ (⋀[Rm A.ring m]^r (Ω[Rm A.ring m⁄Sm m])) := by
  obtain ⟨d, ⟨g⟩⟩ := A.admits
  let P := MvPolynomial (Fin d) S
  let B := Rm A.ring m
  let : Algebra P A.ring := g.map.toRingHom.toAlgebra
  let : IsScalarTower S P A.ring := IsScalarTower.of_algHom g.map
  let : Algebra.Etale P A.ring := g.etale.toAlgebra
  let : Algebra A.ring B := (rmMk A.ring m).toRingHom.toAlgebra
  let : IsScalarTower S A.ring B := IsScalarTower.of_algHom (rmMk A.ring m)
  let : IsScalarTower S (Sm m) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsPushout S (Sm m) A.ring B := rm_pushout A.ring m rfl
  let : Algebra.Smooth S A.ring := g.smooth
  have : Module.Flat (Sm m) B := Module.Flat.isBaseChange S (Sm m) A.ring B Algebra.IsPushout.out
  have hm : (h ^ m : S).Monic := (Polynomial.monic_X_sub_C (1 : ℤ)).pow m
  have : Module.Free ℤ (Sm m) := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  have : Module.Flat ℤ B := Module.Flat.trans ℤ (Sm m) B
  let b := ((KaehlerDifferential.mvPolynomialBasis S (Fin d)).baseChange A.ring).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S P A.ring)
  let b' := (b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquiv S (Sm m) A.ring B)
  have : Module.Free B (⋀[B]^r (Ω[B⁄Sm m])) := Module.Free.of_basis (b'.exteriorPower r)
  have : Module.Flat ℤ (⋀[B]^r (Ω[B⁄Sm m])) := Module.Flat.trans ℤ B _
  infer_instance

end IntegralForms

section Completion

open Submodule

private theorem completion_prime_eq_zero {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree ℤ M] (p : Nat.Primes) (q : ℕ) (hq : q.Prime)
    (x : AdicCompletion (Ideal.span {(p.val : R)}) M) (hx : q • x = 0) : x = 0 := by
  let I : Ideal R := Ideal.span {(p.val : R)}
  have hmem (n : ℕ) (x : M) : x ∈ (I ^ n • ⊤ : Submodule R M) ↔
      ∃ y : M, p.val ^ n • y = x := by
    simp only [I, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  apply AdicCompletion.ext
  intro n
  have he (k : ℕ) : q • AdicCompletion.eval I M k x = 0 := by rw [← map_nsmul, hx, map_zero]
  by_cases hqp : q = p.val
  · -- A residue killed by p at precision n + 1 vanishes at precision n.
    subst q
    obtain ⟨y, hy⟩ := (I ^ (n + 1) • (⊤ : Submodule R M)).mkQ_surjective
      (AdicCompletion.eval I M (n + 1) x)
    have hy' : p.val • y ∈ (I ^ (n + 1) • ⊤ : Submodule R M) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_nsmul, hy]
      exact he _
    obtain ⟨z, hz⟩ := (hmem (n + 1) _).1 hy'
    have hz' : p.val ^ n • z = y := by
      have : HasUniqueDiv M := HasUniqueDiv.of_isTorsionFree ℤ M
      apply nsmul_right_injective p.prop.ne_zero
      simpa only [pow_succ', mul_smul] using hz
    have hy0 : (I ^ n • (⊤ : Submodule R M)).mkQ y = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ((hmem n _).2 ⟨z, hz'⟩)
    have htransition := congrArg (AdicCompletion.transitionMap I M (Nat.le_succ n)) hy
    simp only [AdicCompletion.eval_apply, AdicCompletion.transitionMap_comp_eval_apply] at htransition
    exact htransition.symm.trans hy0
  · -- A prime distinct from p is invertible on each residue module by Bézout.
    have hc : q.Coprime (p.val ^ n) :=
      p.prop.coprime_pow_of_not_dvd (fun hd ↦ hqp ((Nat.prime_dvd_prime_iff_eq p.prop hq).1 hd).symm)
    obtain ⟨y, hy⟩ := (I ^ n • (⊤ : Submodule R M)).mkQ_surjective (AdicCompletion.eval I M n x)
    have hp0 : p.val ^ n • AdicCompletion.eval I M n x = 0 := by
      rw [← hy, ← map_nsmul]
      exact (Submodule.Quotient.mk_eq_zero _).2 ((hmem n _).2 ⟨y, rfl⟩)
    have hb := Nat.gcd_eq_gcd_ab q (p.val ^ n)
    rw [hc.gcd_eq_one, Nat.cast_one] at hb
    have hv := congrArg (fun a : ℤ ↦ a • AdicCompletion.eval I M n x) hb
    rw [one_smul, add_smul, mul_comm (q : ℤ), mul_smul, mul_comm ((p.val ^ n : ℕ) : ℤ),
      mul_smul, natCast_zsmul, natCast_zsmul, he, hp0, smul_zero, smul_zero, add_zero] at hv
    exact hv

/-- Completion at a prime preserves integer torsion-freeness. -/
public theorem completion_torsionFree {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree ℤ M] (p : Nat.Primes) :
    Module.IsTorsionFree ℤ (AdicCompletion (Ideal.span {(p.val : R)}) M) := by
  let I : Ideal R := Ideal.span {(p.val : R)}
  have hnat (q : ℕ) : q ≠ 0 → Function.Injective (q • · : AdicCompletion I M → AdicCompletion I M) := by
    induction q using Nat.recOnMul with
    | zero => exact fun hn ↦ (hn rfl).elim
    | one =>
        intro _ x y hxy
        simpa only [one_nsmul] using hxy
    | prime q hq =>
        exact fun _ ↦ IsSMulRegular.of_right_eq_zero_of_smul (completion_prime_eq_zero p q hq)
    | mul a b ha hb =>
        intro hab x y hxy
        apply hb (right_ne_zero_of_mul hab)
        apply ha (left_ne_zero_of_mul hab)
        simpa only [mul_smul] using hxy
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a x hx
  by_cases ha : a = 0
  · exact Or.inl ha
  refine Or.inr (hnat a.natAbs (Int.natAbs_ne_zero.mpr ha) ?_)
  have hx' : a.natAbs • x = 0 := by
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with h | h
    · rwa [← h]
    · rwa [h, neg_smul, neg_eq_zero] at hx
  exact hx'.trans (nsmul_zero _).symm

end Completion

section RationalProduct

public theorem rat_unit_injective (m : ℕ) (M : ModuleCat.{0} (Sm m))
    [Module.IsTorsionFree ℤ M] (x : M) (hx : (ratUnit m).app M x = 0) : x = 0 := by
  change x ⊗ₜ[ℤ] (1 : ℚ) = (0 : M ⊗[ℤ] ℚ) at hx
  have h := congrArg (TensorProduct.comm ℤ M ℚ) hx
  rw [TensorProduct.comm_tmul, map_zero] at h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ M 1)).1 h
  exact (smul_right_injective M (nonZeroDivisors.coe_ne_zero s)) (hs.trans (smul_zero _).symm)

end RationalProduct
section
variable (m : ℕ)
variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ}

private theorem rm_flat (g : Chart S R d) : Module.Flat ℤ (Rm R m) := by
  let B := Rm R m
  let : Algebra R B := (rmMk R m).toRingHom.toAlgebra
  let : IsScalarTower S R B := IsScalarTower.of_algHom (rmMk R m)
  let : IsScalarTower S (Sm m) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsPushout S (Sm m) R B := rm_pushout R m rfl
  let : Algebra.Smooth S R := g.smooth
  have : Module.Flat (Sm m) B := Module.Flat.isBaseChange S (Sm m) R B Algebra.IsPushout.out
  have hm : (h ^ m : S).Monic := (Polynomial.monic_X_sub_C (1 : ℤ)).pow m
  have : Module.Free ℤ (Sm m) := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  exact Module.Flat.trans ℤ (Sm m) B

private theorem loc_inj (g : Chart S R d) : Function.Injective (rmLocOf R m) := by
  have := rm_flat m g
  refine IsLocalization.injective (M := Submonoid.powers (m.factorial : Rm R m)) (RmLoc R m)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ ?_))
  apply smul_right_injective (Rm R m) (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero m))
  simpa only [natCast_zsmul, nsmul_eq_mul, mul_zero] using hx

end
section
public theorem qInt_regular_of_nat_regular {V : Type*}
    [AddCommGroup V] [Module S V] (m n : ℕ)
    (hh : ∀ x : V, h ^ m • x = 0)
    (hn : Function.Injective (fun x : V ↦ (n : S) • x)) :
    Function.Injective (fun x : V ↦ qInt n • x) := by
  obtain ⟨b, hb⟩ : h ∣ qInt n - (n : S) := by
    have hd : Polynomial.X - 1 ∣ ∑ i ∈ Finset.range n, ((Polynomial.X : S) ^ i - 1) :=
      Finset.dvd_sum fun i _ ↦ by
        simpa only [one_pow] using sub_dvd_pow_sub_pow (Polynomial.X : S) 1 i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one] at hd
    simpa only [h, Masullo.ADII.qInt_eq_sum] using hd
  have hn' : (n : S) = qInt n - h * b := by
    rw [← hb]; ring
  have hz (x : V) (hx : qInt n • x = 0) : x = 0 := by
    have he : ∀ k : ℕ, (n : S) ^ k • x = (- (h*b)) ^ k • x := by
      intro k
      induction k with
      | zero => simp only [pow_zero, one_smul]
      | succ k hk =>
        calc
          (n : S) ^ (k+1) • x = (n : S) • ((n : S)^k • x) := by rw [pow_succ', mul_smul]
          _ = (n : S) • ((-(h*b))^k • x) := by rw [hk]
          _ = (- (h*b)) • ((-(h*b))^k • x) := by
            rw [hn', sub_smul, smul_comm (qInt n), hx, smul_zero, zero_sub, neg_smul]
          _ = (-(h*b))^(k+1) • x := by rw [pow_succ', mul_smul]
    have hmzero : (- (h*b)) ^ m • x = 0 := by
      rw [show -(h*b) = (-b) * h by ring, mul_pow, mul_smul, hh, smul_zero]
    have hi : ∀ k : ℕ, Function.Injective (fun x : V ↦ (n : S)^k • x) := by
      intro k
      induction k with
      | zero => intro u v huv; simpa only [pow_zero, one_smul] using huv
      | succ k hk =>
        intro u v huv
        dsimp only at huv
        rw [pow_succ', mul_smul, mul_smul] at huv
        exact hk (hn huv)
    exact hi m ((he m).trans (hmzero.trans (smul_zero _).symm))
  intro x y hxy
  apply sub_eq_zero.mp
  apply hz
  dsimp only at hxy
  rw [smul_sub, hxy, sub_self]

end
section
public theorem closure_annihilate {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W]
    {V' W' : ℕ → Type*} [∀ a, AddCommGroup (V' a)] [∀ a, Module R (V' a)]
    [∀ b, AddCommGroup (W' b)]
    (π : ∀ a, V →ₗ[R] V' a) (τ : ∀ b, W →+ W' b) (F : V →+ W)
    (gens : Set V)
    (hsep : ∀ w, (∀ b, τ b w = 0) → w = 0)
    (hc : ∀ b, ∃ a, ∀ x, π a x = 0 → τ b (F x) = 0)
    (hg : ∀ x ∈ gens, ∀ c : R, F (c • x) = 0)
    (x : V) (hx : x ∈ ⨅ a : ℕ, ((Submodule.span R gens).map (π a)).comap (π a)) :
    F x = 0 := by
  have hspan : ∀ y ∈ Submodule.span R gens, ∀ c : R, F (c • y) = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hg y hy
    | zero => simp only [smul_zero, map_zero, implies_true]
    | add u v _ _ hu hv =>
      intro c
      rw [smul_add, map_add, hu, hv, add_zero]
    | smul c y _ hy =>
      intro d
      rw [smul_smul, hy]
  apply hsep
  intro b
  obtain ⟨a, ha⟩ := hc b
  rw [Submodule.mem_iInf] at hx
  have hmem : π a x ∈ (Submodule.span R gens).map (π a) := hx a
  obtain ⟨y, hy, hey⟩ := Submodule.mem_map.mp hmem
  have hzero : F y = 0 := by simpa only [one_smul] using hspan y hy 1
  have hd : π a (x - y) = 0 := by rw [map_sub, hey, sub_self]
  have hF := ha (x-y) hd
  rwa [map_sub, hzero, sub_zero] at hF

end

section
public theorem eval_taylor_zero (Y : AffObj) (p : Nat.Primes) (m : ℕ) {n j : ℕ}
    (ε : P[n] →ₐ[S] Y.ring) (K : Fin j ↪o Fin n) (b : P[n])
    (hb : rmLocMap ε m (taylorSetInv (Graph.identityChart n) m K
      (rmLocOf P[n] m (rmMk P[n] m b))) = 0) :
    let g := Graph.identityChart n
    let y : g.complex.X j := fun J ↦ @ite _ (J = K) (Classical.propDecidable _) (algebraMap P[n] _ b) 0
    (taylorEvalQ m g ≫ (ratCC m).map
      (dMap m ε ≫ pUnitC m p (dComplex m Y.ring))).f j
        ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y) = 0 := by
  intro g y
  let x := algebraMap P[n] (AdicCompletion (hIdeal P[n]) P[n]) b
  obtain ⟨a, ha⟩ := (taylorDenom_clears g m K (rmMk P[n] m b)).2
  obtain ⟨d, ⟨u⟩⟩ := Y.admits
  have hz : rmMap ε m a = 0 := by
    apply loc_inj m u
    rw [← rmLocMap_of, ← ha, map_mul, hb, mul_zero, map_zero]
  have hx : AdicCompletion.evalₐ (hIdeal P[n]) m x = (rmMk P[n] m b : Rm P[n] m) :=
    AdicCompletion.evalₐ_of _ _ _
  have ht := taylorEvalQ_spec m g j K x a (by rw [hx]; exact ha.symm)
  let V := (dComplex m P[n]).X j
  let w : V := a • exteriorPower.ιMulti (Rm P[n] m) j (fun k ↦
    KaehlerDifferential.D (Sm m) (Rm P[n] m) (rmMk P[n] m (g.map (MvPolynomial.X (K k)))))
  have hw : (dMap m ε).f j w = 0 := by
    refine (dMap_spec m ε j a (fun k ↦ rmMk P[n] m (g.map (MvPolynomial.X (K k))))).trans ?_
    rw [hz, zero_smul]
    rfl
  let L := ((ratCC m).map (dMap m ε ≫ pUnitC m p (dComplex m Y.ring))).f j
  have ht' : (taylorEvalQ m g).f j ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y) =
      (w ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹) : V ⊗[ℤ] ℚ) := ht
  have hzero : L (w ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹)) = 0 := by
    let P := (pUnitC m p (dComplex m Y.ring)).f j
    have hp : P ((dMap m ε).f j w) = 0 := (congrArg P hw).trans (map_zero P.hom)
    exact (congrArg (fun z ↦ z ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹)) hp).trans
      (TensorProduct.zero_tmul _ _)
  exact (congrArg L ht').trans hzero

public theorem eval_num_zero {n j : ℕ} (Y : AffObj) (m : ℕ) (ε : P[n] →ₐ[S] Y.ring)
    (K : Fin j ↪o Fin n) (i l : Fin n) (hK : ∀ t, K t ≠ i ∧ K t ≠ l)
    (hε : ε (MvPolynomial.X i) = ε (MvPolynomial.X l)) (r : ℕ+) (b : P[n]) :
    let F := fun c ↦ rmLocMap ε m (taylorSetInv (Graph.identityChart n) m K
      (rmLocOf P[n] m (rmMk P[n] m c)))
    let x : P[n] := MvPolynomial.X i
    let y : P[n] := MvPolynomial.X l
    F ((y ^ (r : ℕ) - x ^ (r : ℕ)) * b) = 0 ∧
    F ((∏ a ∈ Finset.range r, (y - algebraMap S P[n] (Polynomial.X ^ a) * x)) * b) = 0 := by
  have hz := taylor_difference ε m K i l hK hε r (rmLocOf P[n] m (rmMk P[n] m b))
  have ht (s : Fin n) : coordLoc (Graph.identityChart n) m s =
      rmLocOf P[n] m (rmMk P[n] m (MvPolynomial.X s)) := by
    rw [coordLoc, Graph.identityChart_map, AlgHom.id_apply]
  simp only [ht, map_pow] at hz
  simp only [map_mul, map_pow, map_sub, map_prod, AlgHom.commutes]
  exact ⟨hz.1, hz.2 r.property⟩

end

section Values
variable (m : ℕ) (p : Nat.Primes) (Y : AffObj) {d r : ℕ} (ε : P[d] →ₐ[S] Y.ring)
  (I : Fin r ↪o Fin d)
local notation "D" => dComplex m Y.ring
local notation "Dp" => Functor.obj (dpFunctor m p) Y

/-- A single exterior component, with the same choice of equality test for all coefficient types. -/
@[expose] public def single {J V : Type} [Zero V] (i : J) (v : V) : J → V :=
  fun j ↦ @ite _ (j = i) (Classical.propDecidable _) v 0

public theorem single_apply {J V : Type} [Zero V] (i : J) (v : V) (j : J) [Decidable (j = i)] :
    single i v j = if j = i then v else 0 := by
  exact congrArg (fun t ↦ @ite _ (j=i) t v 0) (Subsingleton.elim _ _)

public theorem expand {J V : Type} [Fintype J] [AddCommGroup V] (v : J → V) :
    v = ∑ j, single j (v j) := by
  funext j
  simp only [single, Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The inverse Taylor value of a polynomial form in the rationalized completed target. -/
@[expose] public def polyValue (b : P[d]) :
    ((ratCC m).obj Dp).X r :=
  (taylorEvalQ m (Graph.identityChart d) ≫ (ratCC m).map
    (dMap m ε ≫ pUnitC m p D)).f r
    ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
      (single I (algebraMap P[d] (AdicCompletion (hIdeal P[d]) P[d]) b) :
        (Graph.identityChart d).complex.X r))

/-- Ordinary wedge of the differentials of the coordinate images. -/
@[expose] public def omegaForm :
    ⋀[Rm Y.ring m]^r (Ω[Rm Y.ring m⁄Sm m]) :=
  exteriorPower.ιMulti _ _ (fun k ↦ KaehlerDifferential.D (Sm m) (Rm Y.ring m)
    (rmMk Y.ring m (ε (MvPolynomial.X (I k)))))

public theorem polyValue_spec (b : P[d]) (y : Rm P[d] m)
    (hy : rmLocOf _ m y = (taylorDenom m : RmLoc P[d] m) *
      taylorSetInv (Graph.identityChart d) m I (rmLocOf _ m (rmMk _ m b))) :
    polyValue m p Y ε I b =
      (ratC m).map ((pUnitC m p D).f r)
        (((rmMap ε m y • omegaForm m Y ε I) : (D).X r) ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹)) := by
  let g := Graph.identityChart d
  let x := algebraMap P[d] (AdicCompletion (hIdeal P[d]) P[d]) b
  have hx : AdicCompletion.evalₐ (hIdeal P[d]) m x = (rmMk P[d] m b : Rm P[d] m) :=
    AdicCompletion.evalₐ_of _ _ _
  have ht := taylorEvalQ_spec m g r I x y (by rw [hx]; exact hy)
  let L := ((ratCC m).map (dMap m ε ≫ pUnitC m p D)).f r
  refine (congrArg L ht).trans ?_
  have he := dMap_spec m ε r y (fun k ↦ rmMk P[d] m (g.map (MvPolynomial.X (I k))))
  refine congrArg (fun w : (D).X r ↦ (ratC m).map ((pUnitC m p D).f r)
    (w ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) (he.trans ?_)
  simp only [g, Graph.identityChart_map, AlgHom.id_apply, rmMap_mk]
  rfl

public theorem clear_value (b : P[d]) (c : ℕ) (y : Rm Y.ring m)
    (hy : rmLocOf _ m y = (c : RmLoc Y.ring m) *
      rmLocMap ε m (taylorSetInv (Graph.identityChart d) m I (rmLocOf _ m (rmMk _ m b)))) :
    (c : ℤ) • polyValue m p Y ε I b =
      (ratUnit m).app ((Dp).X r) ((pUnitC m p D).f r (y • omegaForm m Y ε I)) := by
  obtain ⟨z,hz⟩ := (taylorDenom_clears (Graph.identityChart d) m I (rmMk P[d] m b)).2
  have he : (c : ℤ) • rmMap ε m z = (taylorDenom m : ℤ) • y := by
    obtain ⟨_,⟨g⟩⟩ := Y.admits
    apply loc_inj m g
    rw [map_zsmul, map_zsmul, ← rmLocMap_of, ← hz, map_mul, map_natCast, hy,
      natCast_zsmul, natCast_zsmul, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]
  rw [polyValue_spec m p Y ε I b z hz.symm]
  let P : (⋀[Rm Y.ring m]^r (Ω[Rm Y.ring m⁄Sm m])) →ₗ[Sm m] ((Dp).X r) := ((pUnitC m p D).f r).hom
  let w := omegaForm m Y ε I
  let q := (taylorDenom m : ℚ)⁻¹
  change (c : ℤ) • (P (rmMap ε m z • w) ⊗ₜ[ℤ] q) = P (y • w) ⊗ₜ[ℤ] (1 : ℚ)
  have hp : (c : ℤ) • P (rmMap ε m z • w) = (taylorDenom m : ℤ) • P (y • w) := by
    rw [← map_zsmul, ← map_zsmul]
    exact congrArg P ((smul_assoc (c : ℤ) (rmMap ε m z) w).symm.trans
      ((congrArg (· • w) he).trans (smul_assoc _ _ _)))
  rw [TensorProduct.smul_tmul', hp, TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (taylorDenom_witness.2 m).ne')]

private theorem last_commute_inv {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (F : RmLoc R m →ₗ[S] RmLoc R m) (j : Fin d)
    (hF : Commute F (taylorChart g m j)) : Commute F (taylorChartInv g m j) := by
  change Commute F (∑ k ∈ Finset.range m, (1 - taylorChart g m j) ^ k)
  exact Commute.sum_right _ _ _ fun k _ ↦
    ((Commute.one_right _).sub_right hF).pow_right k

private theorem last_taylorChartInv_commute {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (i j : Fin d) :
    Commute (taylorChartInv g m i) (taylorChartInv g m j) := by
  exact last_commute_inv g m _ j (last_commute_inv g m _ i (taylorChart_commute g m j i)).symm

private theorem rename_inv {e : ℕ} (κ : Fin d ↪ Fin e)
    (K : Fin r ↪o Fin e) (s : Equiv.Perm (Fin r)) (hs : ∀ i, K (s i) = κ (I i))
    (x : RmLoc P[d] m) :
    taylorSetInv (Graph.identityChart e) m K (rmLocMap (MvPolynomial.rename κ) m x) =
      rmLocMap (MvPolynomial.rename κ) m (taylorSetInv (Graph.identityChart d) m I x) := by
  let ρ := rmLocMap (MvPolynomial.rename κ) m
  have step (i : Fin d) (z : RmLoc P[d] m) :
      taylorChartInv (Graph.identityChart e) m (κ i) (ρ z) =
        ρ (taylorChartInv (Graph.identityChart d) m i z) := by
    have h₁ := LinearMap.congr_fun (taylorChart_inv (Graph.identityChart d) m i).1 z
    have h₂ := taylorChart_rename m κ i (taylorChartInv (Graph.identityChart d) m i z)
    rw [show taylorChart (Graph.identityChart d) m i
      (taylorChartInv (Graph.identityChart d) m i z) = z from h₁] at h₂
    have h₃ := congrArg (taylorChartInv (Graph.identityChart e) m (κ i)) h₂
    exact h₃.symm.trans
      (LinearMap.congr_fun (taylorChart_inv (Graph.identityChart e) m (κ i)).2 _)
  have aux (L : List (Fin d)) (z : RmLoc P[d] m) :
      (L.map fun i ↦ taylorChartInv (Graph.identityChart e) m (κ i)).prod (ρ z) =
        ρ ((L.map fun i ↦ taylorChartInv (Graph.identityChart d) m i).prod z) := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, step]
  let F := taylorChartInv (Graph.identityChart e) m
  let G := fun i ↦ F (κ i)
  have he : taylorSetInv (Graph.identityChart e) m K = ((List.ofFn I).map G).prod := by
    have heq : G ∘ I = (F ∘ K) ∘ s := funext fun i ↦ congrArg F (hs i).symm
    rw [List.map_ofFn, heq]
    refine (s.ofFn_comp_perm (F ∘ K)).symm.prod_eq' (List.pairwise_of_forall_mem_list ?_)
    intro x hx y hy
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hy
    exact last_taylorChartInv_commute _ _ _ _
  rw [he, taylorSetInv, List.ofFn_comp' (fun i ↦ I i) (taylorChartInv (Graph.identityChart d) m)]
  exact aux (List.ofFn I) x

/-- Inverse Taylor respects an arbitrary inclusion of polynomial coordinates,
with the sign of the permutation sorting the target wedge. -/
public theorem polyValue_rename {e : ℕ} (κ : Fin d ↪ Fin e)
    (ε' : P[e] →ₐ[S] Y.ring) (hε : ∀ j, ε' (MvPolynomial.X (κ j)) = ε (MvPolynomial.X j))
    (K : Fin r ↪o Fin e) (s : Equiv.Perm (Fin r)) (hs : ∀ i, K (s i) = κ (I i))
    (b : P[d]) :
    (Equiv.Perm.sign s : ℤ) • polyValue m p Y ε' K (MvPolynomial.rename κ b) =
      polyValue m p Y ε I b := by
  let ren : P[d] →ₐ[S] P[e] := MvPolynomial.rename κ
  obtain ⟨y,hy⟩ := (taylorDenom_clears (Graph.identityChart d) m I (rmMk P[d] m b)).2
  have hy' : rmLocOf P[e] m (rmMap ren m y) = (taylorDenom m : RmLoc P[e] m) *
      taylorSetInv (Graph.identityChart e) m K (rmLocOf _ m (rmMk _ m (ren b))) := by
    rw [← rmLocMap_of, ← hy, map_mul, map_natCast, ← rmMap_mk, ← rmLocMap_of]
    exact congrArg (_ * ·) (rename_inv m I κ K s hs _).symm
  have he : ε'.comp ren = ε := MvPolynomial.algHom_ext fun j ↦ by
    rw [AlgHom.comp_apply, show ren (MvPolynomial.X j) = _ from MvPolynomial.rename_X _ _]
    exact hε j
  have hr : rmMap ε' m (rmMap ren m y) = rmMap ε m y := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    change rmMap ε' m (rmMap ren m (rmMk _ m a)) = rmMap ε m (rmMk _ m a)
    rw [rmMap_mk, rmMap_mk, rmMap_mk, ← AlgHom.comp_apply ε' ren, he]
  let v := fun i ↦ KaehlerDifferential.D (Sm m) (Rm Y.ring m) (rmMk _ m (ε' (MvPolynomial.X (K i))))
  have hw : (Equiv.Perm.sign s : ℤ) • omegaForm m Y ε' K = omegaForm m Y ε I := by
    have h := (exteriorPower.ιMulti (Rm Y.ring m) r).map_perm v s
    simp only [Units.smul_def, Function.comp_def, v, hs, hε] at h
    exact h.symm
  rw [polyValue_spec m p Y ε' K (ren b) (rmMap ren m y) hy', polyValue_spec m p Y ε I b y hy.symm, hr]
  let t := (Equiv.Perm.sign s : ℤ)
  let P : (⋀[Rm Y.ring m]^r (Ω[Rm Y.ring m⁄Sm m])) →ₗ[Sm m] ((Dp).X r) := ((pUnitC m p D).f r).hom
  let q := (taylorDenom m : ℚ)⁻¹
  change t • (P (rmMap ε m y • omegaForm m Y ε' K) ⊗ₜ[ℤ] q) =
    P (rmMap ε m y • omegaForm m Y ε I) ⊗ₜ[ℤ] q
  have hh : t • P (rmMap ε m y • omegaForm m Y ε' K) = P (rmMap ε m y • omegaForm m Y ε I) := by
    rw [← map_zsmul]
    exact congrArg P ((smul_comm t _ _).trans (congrArg (_ • ·) hw))
  rw [TensorProduct.smul_tmul', hh]
end Values
end Masullo.ADI.AffineDiagram.MixedProof
