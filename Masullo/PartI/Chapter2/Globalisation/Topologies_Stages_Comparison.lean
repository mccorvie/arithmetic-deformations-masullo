module

public import Masullo.PartI.Chapter2.Globalisation.Topologies_Stages_Scalars
import Masullo.PartI.Chapter2.Globalisation.Topologies_Stages_Comparison_Imports

/-! # The intrinsic comparison for finite normal charts

Complete Theorem I.2.3.3.1, pp. 65–66. The comparison removes the
ambient generators and uses the additive nerve of the actual tangent
bundle. For a divided equation its degree-one value is the gradient
of that equation in the anchored cotangent coordinates.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone.IntegralNerve
open CategoryTheory AlgebraicTopology HomologicalComplex MvPolynomial
open Masullo.ADII.Affine
open Masullo.Complete.Globalisation.Normal
open TangentNerve (labelTangent label diagonal labelTangent_split cotangentLabel onPoints_mk
  tangentCompatible projectionCompatible)
open IntrinsicBar (vertex coordDual symEquiv symMap_ι)
open scoped TensorProduct Simplicial ChangeOfRings

section Gradient
variable {σ : Type} [Fintype σ] {k K M : Type} [CommRing k] [CommRing K] [Algebra k K]
variable [AddCommGroup M] [Module K M]

private def gradient (x : MvPolynomial σ k →ₐ[k] K) (v : σ → M) (q : MvPolynomial σ k) : M :=
  ∑ i, x (pderiv i q) • v i

private theorem gradient_C (x : MvPolynomial σ k →ₐ[k] K) (v : σ → M) (c : k) :
    gradient x v (C c) = 0 := by
  simp only [gradient, pderiv_C, map_zero, zero_smul, Finset.sum_const_zero]

private theorem gradient_X (x : MvPolynomial σ k →ₐ[k] K) (v : σ → M) (j : σ) :
    gradient x v (X j) = v j := by
  classical
  unfold gradient
  rw [Finset.sum_eq_single j]
  · rw [pderiv_X_self, map_one, one_smul]
  · intro i _ hi
    rw [pderiv_X_of_ne hi.symm, map_zero, zero_smul]
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

private theorem gradient_add (x : MvPolynomial σ k →ₐ[k] K) (v : σ → M) (q r : MvPolynomial σ k) :
    gradient x v (q+r) = gradient x v q + gradient x v r := by
  simp only [gradient, map_add, add_smul, Finset.sum_add_distrib]

private theorem gradient_mul (x : MvPolynomial σ k →ₐ[k] K) (v : σ → M) (q r : MvPolynomial σ k) :
    gradient x v (q*r) = x r • gradient x v q + x q • gradient x v r := by
  simp only [gradient, pderiv_mul, map_add, map_mul, add_smul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

private theorem gradient_rename {τ : Type} [Fintype τ] {S N : Type} [CommRing S] [Algebra k S]
    [AddCommGroup N] [Module S N] (f : K →+* S) (u : M →ₛₗ[f] N) (a : σ → τ)
    (x : MvPolynomial σ k →ₐ[k] K) (y : MvPolynomial τ k →ₐ[k] S)
    (h : ∀ q, y (rename a q) = f (x q)) (v : σ → M) (w : τ → N)
    (hv : ∀ j, u (v j) = w (a j)) (q : MvPolynomial σ k) :
    u (gradient x v q) = gradient y w (rename a q) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [rename_C, gradient_C, gradient_C, map_zero]
  | add q r hq hr => rw [map_add, gradient_add, gradient_add, map_add, hq, hr]
  | mul_X q j hq =>
    rw [map_mul, gradient_mul, gradient_mul, map_add, map_smulₛₗ, map_smulₛₗ, hq,
      ← h, ← h, rename_X, gradient_X, gradient_X, hv]
end Gradient

section Stage
attribute [local instance high] Ring.toIntAlgebra
variable (p m : ℕ) [Fact p.Prime] [NeZero m]
local notation "U" => (completeBase p m)
local notation "t" => (algebraMap (Polynomial ℤ) U (cycl m))
local notation "s" => (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cycl m))
local notation "L" => (Residue p m)
local notation "L₀" => (U ⧸ Ideal.span {t})
local notation "ModL" => (ModuleCat L₀ : Type 1)
local notation "SmoothZ" => smoothRings.FullSubcategory
variable (A : SmoothZ) (W : generatingSets A.obj)
local notation "K" => (L ⊗[ℤ] A.obj)
local notation "Ω" => Ω[K⁄L]
local notation "Td" => Module.Dual K Ω
local notation "idT" => (LinearMap.id : Td →ₗ[K] Td)
local notation "T" => labelTangent L A W
local notation "D" => chart U A W s
local notation "P[" j "]" => MvPolynomial (Fin ((j+1)*W.val.card)) L
local notation "I[" j "]" => Ideal.map (MvPolynomial.map (algebraMap ℤ L)) (relations A W j)
local notation "BA[" j "]" => SymmetricAlgebra K (Fin j →₀ Ω)

private local instance omega_finite : Module.Finite K Ω := TangentNerve.omegaFinite L A
private local instance omega_projective : Module.Projective K Ω := TangentNerve.omegaProjective L A

private def eval (j : ℕ) : P[j] →ₐ[L] K :=
  (coefficients A W L j).toAlgHom.comp (Ideal.Quotient.mkₐ L I[j])

private def values (j : ℕ) (i : Fin ((j+1)*W.val.card)) : Fin j →₀ Ω :=
  vertex (R := K) Ω (finProdFinEquiv.symm i).1 (cotangentLabel L A W (finProdFinEquiv.symm i).2)

private def barRing (j : ℕ) : PolynomialNerve.ring D j →+* BA[j] :=
  (symEquiv _ (coordDual Ω j)).symm.toRingHom.comp
    ((TangentNerve.pullback (TangentNerve.onPoints (tangentCompatible T) j)).toRingHom.comp
      (toFunctions p m A W j))

private theorem barRing_scalar (j : ℕ) (v : U) :
    barRing p m A W j (algebraMap U _ v) =
      algebraMap K BA[j] (algebraMap L K (projection p m v)) := by
  change (symEquiv _ (coordDual Ω j)).symm
    (TangentNerve.pullback (TangentNerve.onPoints (tangentCompatible T) j)
      (toFunctions p m A W j (algebraMap U _ v))) = _
  rw [toFunctions_scalar, AlgHom.commutes, AlgEquiv.commutes]

private theorem barRing_label {j : ℕ} (v : Fin (j+1)) (i : Fin W.val.card) :
    barRing p m A W j ⟨X (finProdFinEquiv (v,i)), (D).hasX j _⟩ =
      algebraMap K BA[j] (label L A W i) := by
  change (symEquiv _ (coordDual Ω j)).symm
    (TangentNerve.pullback (TangentNerve.onPoints (tangentCompatible T) j)
      (toFunctions p m A W j ⟨X (finProdFinEquiv (v,i)), (D).hasX j _⟩)) = _
  rw [toFunctions_label, AlgHom.commutes, AlgEquiv.commutes]

private theorem gradient_pairing {j : ℕ} (q : I[j]) :
    (TangentNerve.onPoints (tangentCompatible T) j).dualMap
      (conormalEquiv A W L j (I[j].toCotangent q)) =
        coordDual Ω j (gradient (eval p m A W j) (values p m A W j) q.val) := by
  apply LinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := (diagonal idT j).mkQ_surjective z
  let y' : Fin (j+1) → Td := fun a => y a - y 0
  have hz : (diagonal idT j).mkQ y = (diagonal idT j).mkQ y' := by
    apply (TangentNerve.quotient_eq _ _ _).2
    refine ⟨funext fun a => ?_, y 0, ?_⟩
    · change y a.succ - y a.castSucc = (y a.succ - y 0) - (y a.castSucc - y 0)
      rw [sub_sub_sub_cancel_right]
    · change y 0 = y 0 - y 0 + y 0
      rw [sub_self, zero_add]
  rw [hz, LinearMap.dualMap_apply, onPoints_mk, conormalEquiv_apply]
  simp only [gradient, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg₂ (· * ·)
  · rfl
  · rw [values, IntrinsicBar.coordDual_vertex]
    change T (y' (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 =
      (y' (finProdFinEquiv.symm i).1 - y' 0) (cotangentLabel L A W (finProdFinEquiv.symm i).2)
    rw [show y' 0 = 0 from sub_self _, sub_zero]
    exact TangentNerve.tangent_apply _ _ _

private theorem barRing_divided {j : ℕ} (q : relations A W j) :
    barRing p m A W j ⟨divided s q.val,
      Algebra.subset_adjoin (Or.inr ⟨_, q.property, rfl⟩)⟩ =
      SymmetricAlgebra.ι K _ (gradient (eval p m A W j) (values p m A W j)
        (MvPolynomial.map (algebraMap ℤ L) q.val)) := by
  change (symEquiv _ (coordDual Ω j)).symm
    (TangentNerve.pullback (TangentNerve.onPoints (tangentCompatible T) j)
      (toFunctions p m A W j ⟨divided s q.val, _⟩)) = _
  rw [toFunctions_divided, TangentNerve.pullback, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply, gradient_pairing]
  apply (symEquiv _ (coordDual Ω j)).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (symMap_ι _ _ _).symm

local notation "AltK" => alternatingCofaceMapComplex (ModuleCat K)
local notation "AltL" => alternatingCofaceMapComplex ModL
local notation "G" => ModuleCat.restrictScalars (algebraMap L K : L₀ →+* K)

@[expose] def barComplex : CochainComplex ModL ℕ := ((G).mapHomologicalComplex _).obj
  ((AltK).obj (IntrinsicBar.modules (R := K) Ω))

def barChartMap : model p m none A W ⟶ barComplex p m A :=
  (chartIso p m A W).hom ≫ ((G).mapHomologicalComplex _).map
    ((AltK).map (TangentNerve.integralMap (tangentCompatible T) ≫
      (IntrinsicBar.tangentIso Ω).inv))

/-- Paper: Complete Theorem I.2.3.3.1 (proof), p. 65. The ordinary normal
chart computes the additive tangent-bundle nerve via restriction to tangent
vertices. -/
theorem barChartMap_quasiIso : QuasiIso (barChartMap p m A W) := by
  obtain ⟨q,hq⟩ := labelTangent_split L A W
  have : QuasiIso ((AltK).map (TangentNerve.integralMap (tangentCompatible T))) :=
    TangentNerve.integral_restriction_quasiIso T q hq
  have : QuasiIso ((AltK).map (TangentNerve.integralMap (tangentCompatible T) ≫
    (IntrinsicBar.tangentIso Ω).inv)) := by rw [Functor.map_comp]; infer_instance
  have : (G).PreservesHomology := inferInstance
  have h₂ : QuasiIso (((G).mapHomologicalComplex (ComplexShape.up ℕ)).map
    ((AltK).map (TangentNerve.integralMap (tangentCompatible T) ≫
      (IntrinsicBar.tangentIso Ω).inv))) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  have h₁ : QuasiIso (chartIso p m A W).hom := quasiIso_of_isIso _
  unfold barChartMap
  exact quasiIso_comp _ _ (hφ := h₁) (hφ' := h₂)

private theorem barChartMap_pure (j : ℕ) (x : PolynomialNerve.ring D j) :
    (barChartMap p m A W).f j (pureTensor p m none A W j 1 x) =
      barRing p m A W j x := by
  -- All three maps after the chart iso act on the underlying additive group.
  change (symEquiv _ (coordDual Ω j)).symm
      (TangentNerve.pullback (TangentNerve.onPoints (tangentCompatible T) j)
        ((chartIso p m A W).hom.f j (pureTensor p m none A W j 1 x))) = _
  rw [chartIso_pure]
  rfl

/-- Formula for the differential of the ordinary additive bar complex. -/
theorem bar_d (j : ℕ) (x : BA[j]) :
    (barComplex p m A).d j (j+1) x =
      ∑ a : Fin (j+2), (-1 : ℤ) ^ a.val •
        IntrinsicBar.symMap _ (IntrinsicBar.linearSubst (R := K) Ω (SimplexCategory.δ a).toOrderHom) x := by
  change ((AltK).obj (IntrinsicBar.modules (R := K) Ω)).d j (j+1) x = _
  rw [Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d, AlternatingCofaceMapComplex.objD]
  change (IntrinsicBar.modules (R := K) Ω).obj ⦋j⦌ at x
  change (∑ a : Fin (j+2), (-1 : ℤ) ^ a.val •
    ((IntrinsicBar.modules (R := K) Ω).map (SimplexCategory.δ a))).hom x = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  erw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  rfl

end Stage
section Labels
attribute [local instance high] Ring.toIntAlgebra
variable (p m : ℕ) [Fact p.Prime] [NeZero m]
local notation "U" => (completeBase p m)
local notation "t" => (algebraMap (Polynomial ℤ) U (cycl m))
local notation "s" => (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cycl m))
local notation "L" => (Residue p m)
local notation "L₀" => (U ⧸ Ideal.span {t})
local notation "SmoothZ" => smoothRings.FullSubcategory
variable {A B : SmoothZ} (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
local notation "K[" A "]" => (L ⊗[ℤ] (ObjectProperty.FullSubcategory.obj (C := CommRingCat) (P := smoothRings) A))
local notation "Ω[" A "]" => Ω[K[A]⁄L]
local notation "D[" A "," V "]" => chart U A V s
local notation "I[" A "," V "," j "]" => Ideal.map (MvPolynomial.map (algebraMap ℤ L)) (relations A V j)
local notation "O[" A "," j "]" => SymmetricAlgebra K[A] (Fin j →₀ Ω[A])
local notation "F" => (IntrinsicBar.ringMap L f.hom.hom)
local notation "u" => (IntrinsicBar.omegaMap F)
local notation "ρ[" hw "," j "]" => (labels f V W hw j)
local notation "idx(" v "," i ")" => finProdFinEquiv (v,i)

private theorem label_relabel (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (i : Fin V.val.card) :
    F (label L A V i) = label L B W (labelMap f V W hw i) := by
  rw [label, label, IntrinsicBar.ringMap_tmul, labelMap, Equiv.symm_apply_apply]

private theorem eval_relabel (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) (q : MvPolynomial (Fin ((j+1)*V.val.card)) L) :
    eval p m B W j (rename ρ[hw,j] q) = F (eval p m A V j q) := by
  suffices (eval p m B W j).comp (rename ρ[hw,j]) = (F).comp (eval p m A V j) from
    AlgHom.congr_fun this q
  apply MvPolynomial.algHom_ext
  intro i
  obtain ⟨⟨v,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [AlgHom.comp_apply, rename_X, labels, Equiv.symm_apply_apply, eval,
    Ideal.Quotient.mkₐ_eq_mk]
  erw [coefficients_X, coefficients_X]
  exact (label_relabel p m f V W hw k).symm

private theorem values_relabel (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) (i : Fin ((j+1)*V.val.card)) :
    Finsupp.mapRange.linearMap u (values p m A V j i) = values p m B W j (ρ[hw,j] i) := by
  obtain ⟨⟨v,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [values, labels, Equiv.symm_apply_apply, IntrinsicBar.mapRange_vertex,
    cotangentLabel, IntrinsicBar.omegaMap_D, label_relabel p m f V W hw]

private theorem integral_relations_kernel (A : SmoothZ) (W : generatingSets A.obj) (j : ℕ) :
    relations A W j = RingHom.ker (aeval (R := ℤ) (fun i => (1 : ℤ) ⊗ₜ[ℤ] blockValue A W j i)) := by
  have h := block_kernel A W ℤ j
  have idmap : MvPolynomial.map (algebraMap ℤ ℤ) =
      RingHom.id (MvPolynomial (Fin ((j+1)*W.val.card)) ℤ) := RingHom.ext fun x => MvPolynomial.map_id x
  rw [idmap, Ideal.map_id] at h
  exact h.symm

private theorem relabel_mem (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) {q} (hq : q ∈ relations A V j) :
    rename ρ[hw,j] q ∈ relations B W j := by
  let g := (IntrinsicBar.ringMap ℤ f.hom.hom).toRingHom.toIntAlgHom
  have he : (aeval (R := ℤ) (fun i => (1 : ℤ) ⊗ₜ[ℤ] blockValue B W j i)).comp (rename ρ[hw,j]) =
      g.comp (aeval (R := ℤ) (fun i => (1 : ℤ) ⊗ₜ[ℤ] blockValue A V j i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aeval_X, aeval_X]
    change _ = IntrinsicBar.ringMap ℤ f.hom.hom (1 ⊗ₜ[ℤ] blockValue A V j i)
    rw [IntrinsicBar.ringMap_tmul]
    simp only [blockValue, labels, labelMap, Equiv.symm_apply_apply]
  rw [integral_relations_kernel, RingHom.mem_ker] at hq ⊢
  rw [← AlgHom.comp_apply, he, AlgHom.comp_apply, hq, map_zero]

private theorem barRing_natural_scalar (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) (v : U) :
    barRing p m B W j (renameRing p m f V W none hw j (algebraMap U _ v)) =
      IntrinsicBar.map u j (barRing p m A V j (algebraMap U _ v)) := by
  calc
    _ = barRing p m B W j (algebraMap U _ v) := congrArg _ ((renameRing p m f V W none hw j).commutes v)
    _ = algebraMap K[B] O[B,j] (algebraMap L K[B] (projection p m v)) := barRing_scalar p m B W j v
    _ = IntrinsicBar.map u j (algebraMap K[A] O[A,j] (algebraMap L K[A] (projection p m v))) := by
      rw [IntrinsicBar.map, SymmetricAlgebra.mapₛₗ_algebraMap]
      exact congrArg (algebraMap K[B] O[B,j]) ((F).commutes _).symm
    _ = _ := congrArg _ (barRing_scalar p m A V j v).symm

private theorem barRing_natural_label (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) (v : Fin (j+1)) (k : Fin V.val.card) :
    barRing p m B W j (renameRing p m f V W none hw j
        ⟨X idx(v,k), (D[A,V]).hasX j _⟩) =
      IntrinsicBar.map u j (barRing p m A V j ⟨X idx(v,k), (D[A,V]).hasX j _⟩) := by
  have h : renameRing p m f V W none hw j ⟨X idx(v,k), (D[A,V]).hasX j _⟩ =
      ⟨X idx(v,labelMap f V W hw k), (D[B,W]).hasX j _⟩ := by
    apply Subtype.ext
    rw [renameRing_val, rename_X]
    simp only [labels, Equiv.symm_apply_apply]
  calc
    _ = barRing p m B W j ⟨X idx(v,labelMap f V W hw k), (D[B,W]).hasX j _⟩ :=
      congrArg (barRing p m B W j) h
    _ = algebraMap K[B] O[B,j] (label L B W (labelMap f V W hw k)) :=
      barRing_label p m B W v _
    _ = IntrinsicBar.map u j (algebraMap K[A] O[A,j] (label L A V k)) := by
      rw [IntrinsicBar.map, SymmetricAlgebra.mapₛₗ_algebraMap]
      exact congrArg (algebraMap K[B] O[B,j]) (label_relabel p m f V W hw k).symm
    _ = _ := congrArg _ (barRing_label p m A V v k).symm

private theorem gradient_relabel (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) (q : MvPolynomial (Fin ((j+1)*V.val.card)) ℤ) :
    Finsupp.mapRange.linearMap u (gradient (eval p m A V j) (values p m A V j)
      (MvPolynomial.map (algebraMap ℤ L) q)) =
    gradient (eval p m B W j) (values p m B W j)
      (MvPolynomial.map (algebraMap ℤ L) (rename ρ[hw,j] q)) := by
  rw [map_rename]
  exact gradient_rename (F).toRingHom (Finsupp.mapRange.linearMap u) ρ[hw,j]
    (eval p m A V j) (eval p m B W j) (eval_relabel p m f V W hw j)
    (values p m A V j) (values p m B W j) (values_relabel p m f V W hw j) _

private theorem barRing_natural_divided (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) (q : relations A V j) :
    barRing p m B W j (renameRing p m f V W none hw j
        ⟨divided s q.val, Algebra.subset_adjoin (Or.inr ⟨_, q.property, rfl⟩)⟩) =
      IntrinsicBar.map u j (barRing p m A V j
        ⟨divided s q.val, Algebra.subset_adjoin (Or.inr ⟨_, q.property, rfl⟩)⟩) := by
  let q' : relations B W j := ⟨rename ρ[hw,j] q.val, relabel_mem f V W hw j q.property⟩
  have h : renameRing p m f V W none hw j ⟨divided s q.val,
    Algebra.subset_adjoin (Or.inr ⟨_, q.property, rfl⟩)⟩ =
    ⟨divided s q'.val, Algebra.subset_adjoin (Or.inr ⟨_, q'.property, rfl⟩)⟩ := by
    apply Subtype.ext
    rw [renameRing_val]
    change rename ρ[hw,j] (divided s q.val) = divided s (rename ρ[hw,j] q.val)
    rw [divided, divided, map_mul, rename_C, map_rename]
  calc
    _ = barRing p m B W j ⟨divided s q'.val, Algebra.subset_adjoin (Or.inr ⟨_, q'.property, rfl⟩)⟩ :=
      congrArg (barRing p m B W j) h
    _ = SymmetricAlgebra.ι K[B] _ (gradient (eval p m B W j) (values p m B W j)
          (MvPolynomial.map (algebraMap ℤ L) q'.val)) := barRing_divided p m B W q'
    _ = SymmetricAlgebra.ι K[B] _ (Finsupp.mapRange.linearMap u
          (gradient (eval p m A V j) (values p m A V j)
            (MvPolynomial.map (algebraMap ℤ L) q.val))) :=
      congrArg (SymmetricAlgebra.ι K[B] _) (gradient_relabel p m f V W hw j q.val).symm
    _ = IntrinsicBar.map u j (SymmetricAlgebra.ι K[A] _ (gradient (eval p m A V j)
          (values p m A V j) (MvPolynomial.map (algebraMap ℤ L) q.val))) :=
      (SymmetricAlgebra.mapₛₗ_ι _ _ _).symm
    _ = _ := congrArg _ (barRing_divided p m A V q).symm

private theorem barRing_natural (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) :
    (barRing p m B W j).comp (renameRing p m f V W none hw j).toRingHom =
      (IntrinsicBar.map u j).comp (barRing p m A V j) := by
  apply chart_ext
  · exact barRing_natural_scalar p m f V W hw j
  · intro i
    obtain ⟨⟨v,k⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact barRing_natural_label p m f V W hw j v k
  · exact barRing_natural_divided p m f V W hw j

private def barTermMap (j : ℕ) : (barComplex p m A).X j ⟶ (barComplex p m B).X j := by
  letI : Module L₀ O[A,j] := Module.compHom _ (algebraMap L K[A] : L₀ →+* K[A])
  letI : Module L₀ O[B,j] := Module.compHom _ (algebraMap L K[B] : L₀ →+* K[B])
  let g : O[A,j] →ₗ[L₀] O[B,j] :=
    { toFun := IntrinsicBar.map u j
      map_add' := map_add _
      map_smul' := fun c x => by
        change IntrinsicBar.map u j (algebraMap L K[A] c • x) =
          algebraMap L K[B] c • IntrinsicBar.map u j x
        rw [IntrinsicBar.map, SymmetricAlgebra.mapₛₗ_smul]
        exact congrArg (· • _) ((F).commutes c) }
  exact ConcreteCategory.ofHom (C := ModuleCat L₀) g

def barMap : barComplex p m A ⟶ barComplex p m B where
  f j := barTermMap p m f j
  comm' j l hjl := by
    obtain rfl : j + 1 = l := hjl
    apply ConcreteCategory.hom_ext
    intro x
    change O[A,j] at x
    change (barComplex p m B).d j (j+1) (IntrinsicBar.map u j x) =
      IntrinsicBar.map u (j+1) ((barComplex p m A).d j (j+1) x)
    rw [bar_d, bar_d, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_zsmul, IntrinsicBar.map_subst]

/-- The map of intrinsic complexes acts by the semilinear map of differentials
on each symmetric algebra. -/
theorem barMap_apply (j : ℕ) (x : O[A,j]) :
    (barMap p m f).f j x = IntrinsicBar.map u j x := by rfl

private theorem barChartMap_natural_pure (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) (x : PolynomialNerve.ring D[A,V] j) :
    (barChartMap p m B W).f j
        ((changeLabels p m f V W none hw).f j (pureTensor p m none A V j 1 x)) =
      (barMap p m f).f j ((barChartMap p m A V).f j (pureTensor p m none A V j 1 x)) := by
  let y := renameRing p m f V W none hw j x
  have hc := changeLabels_pure p m f V W none hw j 1 x
  have hA := barChartMap_pure p m A V j x
  have hB := barChartMap_pure p m B W j y
  have hM := barMap_apply p m f j (barRing p m A V j x)
  have hn := DFunLike.congr_fun (barRing_natural p m f V W hw j) x
  exact (congrArg (fun z => (barChartMap p m B W).f j z) hc).trans
    (hB.trans (hn.trans (hM.symm.trans (congrArg (fun z => (barMap p m f).f j z) hA.symm))))

/-- Paper: Complete Theorem I.2.3.3.1 (proof), pp. 65–66. The comparison with
the tangent-bundle nerve commutes with the actual relabelling maps, including
maps that repeat a generator. -/
theorem barChartMap_natural (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    changeLabels p m f V W none hw ≫ barChartMap p m B W =
      barChartMap p m A V ≫ barMap p m f := by
  apply HomologicalComplex.Hom.ext
  funext j
  rw [comp_f, comp_f]
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨x, rfl⟩ := pureTensor_surj p m A V j z
  exact barChartMap_natural_pure p m f V W hw j x
end Labels

end Masullo.ADII.Hab.PowerDescent.NormalCone.IntegralNerve
