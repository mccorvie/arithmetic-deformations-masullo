module

public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalence_Restriction
public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalence_Operators

/-! # Differentiating classical crystals

We use the Taylor differential equation on modules annihilated by h.
Finiteness and projectivity are imposed over the classical vertex. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (Frame classicalBundles)
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Frame.TaylorEquivalence
open Masullo.Complete.UncompletedCrystalline
open scoped Simplicial TensorProduct NewtonTensor
local notation "Sm" => smoothRings.FullSubcategory
local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "B(" F "," n ")" => (CategoryTheory.Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "CrisLF(" U ")" => ObjectProperty.FullSubcategory (classicalBundles
  (integralSituation (AlgebraicGeometry.Spec (ObjectProperty.FullSubcategory.obj U))))
local notation "Hat(" U ")" => HatCrys (smoothSpec.obj (op U))

open ModuleCat PowerSeries
namespace ClassicalSite
variable {F : Frame}
local notation "D(" F ")" => PDnerve (Frame.R F) (Frame.R F) rfl
local notation "q(" F "," a ")" => CommRingCat.Hom.hom (NatTrans.app (frameProjection F) a)
local notation "P(" F ")" => (Functor.obj D(F) ⦋0⦌ : CommRingCat)
local notation "s(" F ")" => RingHom.comp q(F,⦋0⦌) (RingEquiv.toRingHom (RingEquiv.symm (vertexIso F)))

section Scalars

private theorem special_constant (r : F.R.obj) : s(F) (C r) = pdVertex F r := by
  change q(F,⦋0⦌) (F.vertexIso.symm (C r)) = _
  rw [vertexIso_symm_apply, powerAnchor_C]
  exact PDFrame.frameEquiv_vertex F ⦋0⦌ 0 r

private theorem special_ker (r : A(F)) : s(F) r = 0 ↔ constantCoeff r = 0 := by
  rw [RingHom.comp_apply, (frameProjection_quot F ⦋0⦌).ker, ← powerAnchor_X, ← vertexIso_symm_apply, ← X_dvd_iff]
  exact map_dvd_iff F.vertexIso.symm

private theorem special_cc (r : A(F)) : s(F) r = pdVertex F (constantCoeff r) := by
  rw [← special_constant, ← sub_eq_zero, ← map_sub, special_ker, map_sub, constantCoeff_C, sub_self]

/-- Identification of the classical vertex with the original smooth ring. -/
def vertexEquiv (F : Frame) : F.R.obj ≃+* P(F) :=
  RingEquiv.ofBijective (s(F).comp C) (by
    constructor
    · intro x y h
      change s(F) (C x) = s(F) (C y) at h
      rwa [← sub_eq_zero, ← map_sub, special_ker, map_sub, constantCoeff_C,
        constantCoeff_C, sub_eq_zero] at h
    · intro x
      obtain ⟨b,rfl⟩ := (frameProjection_quot F ⦋0⦌).onto x
      obtain ⟨r,rfl⟩ := F.vertexIso.symm.surjective b
      exact ⟨constantCoeff r, (special_constant _).trans (special_cc r).symm⟩)

theorem vertexEquiv_apply (r : F.R.obj) : vertexEquiv F r = pdVertex F r :=
  special_constant r

end Scalars

section Axis
local notation "I(" F ")" => Fin (Frame.dim F) → ℕ
private def axis (i : Fin F.dim) : ℕ → Fin 1 → I(F)
  | 0 => 0
  | n+1 => lastSucc i (axis i n)

private theorem axis_apply (i : Fin F.dim) (n : ℕ) : axis (F := F) i n 0 i = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [axis, lastSucc, show Fin.last 0 = 0 from rfl, ite_eq_left rfl, ih]

variable {M : Type} [AddCommGroup M] [Module A(F) M]

private theorem scalar_bound (i : Fin F.dim) (b : B(F,1)) (m : ℕ+) :
    ∃ N, ∀ k : ℕ, N ≤ k → ∃ u v : A(F),
      F.taylorCoeff 1 b (fun _ => axis (F := F) i k 0) = m.val • u + PowerSeries.X * v := by
  have ht := coeff_restricted (b ⊗ₜ[A(F)] (1 : A(F))) m 1
  obtain ⟨N,hN⟩ := (ht.image (fun ν => ν 0 i)).bddAbove
  refine ⟨N+1, fun k hk => ?_⟩
  have he : ∃ w z : A(F), coeff₀ (b ⊗ₜ[A(F)] (1 : A(F))) (axis (F := F) i k 0) =
      m.val • w + (PowerSeries.X ^ (1 : ℕ+).val : A(F)) • z := by
    by_contra hn
    have e := hN (Set.mem_image_of_mem (fun ν : Fin 1 → I(F) => ν 0 i) (show axis (F := F) i k ∈ _ from hn))
    rw [axis_apply] at e
    exact (Nat.not_le_of_lt hk) e
  simpa only [coeff_tmul, smul_eq_mul, mul_one, PNat.one_coe, pow_one] using he

private theorem module_bound (i : Fin F.dim) (z : B(F,1) ⊗[A(F)] M)
    (hz : ∀ x : M, (PowerSeries.X : A(F)) • x = 0) (m : ℕ+) :
    ∃ N, ∀ k : ℕ, N ≤ k → ∃ w : M, coeff₀ z (axis (F := F) i k 0) = m.val • w := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    obtain ⟨N,hN⟩ := scalar_bound i b m
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨u,v,h⟩ := hN k hk
    refine ⟨u • x, ?_⟩
    rw [coeff_tmul, h, add_smul, mul_smul, hz, add_zero, smul_assoc]
  | add x y hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨l,hl⟩ := hy
    refine ⟨max n l, fun k hk => ?_⟩
    obtain ⟨u,hu⟩ := hn k (max_le_iff.mp hk).1
    obtain ⟨v,hv⟩ := hl k (max_le_iff.mp hk).2
    exact ⟨u+v, by rw [coeff_add, hu, hv, smul_add]⟩

end Axis

section Differentiate
local notation "V(" F "," Z ")" => (Functor.obj (restrictScalars q(F,⦋0⦌)) (Strat.M Z) : ModuleCat B(F,0))
local notation "M(" F "," Z ")" => (Functor.obj (restrictScalars s(F)) (Strat.M Z) : ModuleCat A(F))
private def pdCoord (Z : Strat D(F)) :
    M(F,Z) ≃ₛₗ[F.vertexIso.symm.toRingHom] V(F,Z) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local notation "coord(" F "," Z ")" => pdCoord (F := F) Z
local notation "L(" F "," Z ")" => readEdge coord(F,Z) (Stratification.ε (supportedStrat (F := F) Z))
variable (Z : Strat D(F))

private theorem normal : L(F,Z).Normal :=
  (TaylorEquivalence.normal_iff coord(F,Z) (realizes_read _ _)).mp (supportedStrat (F := F) Z).normalized

private theorem triangle : L(F,Z).Triangle :=
  (triangle_iff coord(F,Z) (realizes_read _ _)).mp (supportedStrat (F := F) Z).cocycle

private theorem scalar (a : A(F)) (x : M(F,Z)) :
    a • x = vertexEquiv F (constantCoeff a) • (x : Z.M) := by
  change s(F) a • (x : Z.M) = _
  rw [special_cc, vertexEquiv_apply]

private theorem readFirst (i : Fin F.dim) (z : B(F,1) ⊗[A(F)] M(F,Z)) :
    (jacksonCoefficient F i).withModule V(F,Z) (asPull coord(F,Z) 1 z) =
      coeff₀ z (lastSucc i (0 : Fin 1 → Fin F.dim → ℕ) 0) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add, hx, hy, coeff_add]; rfl
  | tmul b x =>
    have h (μ : Fin 1 → Fin F.dim → ℕ) : (fun _ : Fin 1 => μ 0) = μ := by
      funext j
      exact congrArg μ (Subsingleton.elim _ _)
    erw [asPull_tmul, pt_eq, EdgeCoefficient.withModule_pure, jacksonCoefficient_taylor,
      coeff_tmul, h]
    rfl

private theorem op_eq (i : Fin F.dim) (x : Z.M) :
    (L(F,Z)).op i x = edgeOperator (pdCoefficient F i) Z x := by
  have h := realizes_read coord(F,Z) (supportedStrat (F := F) Z).ε x
  erw [pt_eq] at h
  refine Eq.trans ?_ (supportedStrat_coefficient Z i x)
  erw [h, readFirst, Edge.op_apply]
  exact coeff_diff i ((L(F,Z)).val x) 0

private theorem axis_coeff (i : Fin F.dim) (n : ℕ) (v : M(F,Z)) :
    coeff₀ (M := M(F,Z)) ((L(F,Z)).val v) (axis (F := F) i n 0) =
      (edgeOperator (pdCoefficient F i) Z)^[n] v := by
  induction n generalizing v with
  | zero => exact normal Z v
  | succ n ih =>
    erw [axis, ← coeff_diff, Edge.differential _ (triangle Z), ih, Function.iterate_succ_apply]
    exact congrArg ((edgeOperator (pdCoefficient F i) Z)^[n]) (op_eq Z i v)

private theorem quasi (i : Fin F.dim) (x : Z.M) (n : ℕ+) :
    ∃ N, ∀ k : ℕ, N ≤ k → ∃ w : Z.M,
      (edgeOperator (pdCoefficient F i) Z)^[k] x = n.val.factorial • w := by
  have hz (v : M(F,Z)) : (PowerSeries.X : A(F)) • v = 0 := by
    erw [scalar Z, constantCoeff_X, map_zero, zero_smul]
  obtain ⟨N,hN⟩ := module_bound (F := F) i ((L(F,Z)).val x) hz
    ⟨n.val.factorial, Nat.factorial_pos _⟩
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨w,hw⟩ := hN k hk
  exact ⟨w, (axis_coeff Z i k x).symm.trans hw⟩

end Differentiate


section Ordinary
local notation "R(" F ")" => (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "V(" F "," Z ")" => (Functor.obj
  (restrictScalars (RingEquiv.toRingHom (vertexEquiv F))) (Strat.M Z) : ModuleCat R(F))

local instance vertexInv (F : Frame) :
    RingHomInvPair (vertexEquiv F).toRingHom (vertexEquiv F).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (vertexEquiv F)

local instance vertexInvSymm (F : Frame) :
    RingHomInvPair (vertexEquiv F).symm.toRingHom (vertexEquiv F).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (vertexEquiv F)

private def scalarEquiv (Z : Strat D(F)) :
    V(F,Z) ≃ₛₗ[(vertexEquiv F).toRingHom] Z.M where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The finite projective
ordinary connection determined by a PD stratification, with the differential
obtained by extracting the linear coefficient in the second block. -/
@[expose] def pdOrdinary (F : Frame) (Z : Strat D(F)) : F.Ordinary where
  M := V(F,Z)
  finite := by
    have := Z.fin
    exact Module.Finite.of_surjective (scalarEquiv Z).symm.toLinearMap
      (scalarEquiv Z).symm.surjective
  projective := by
    have := Z.proj
    exact Module.Projective.of_equiv (scalarEquiv Z).symm
  nabla i := edgeOperator (pdCoefficient F i) Z
  leibniz i r x := by
    have h := (readEdge (pdCoord Z) (supportedStrat (F := F) Z).ε).op_leibniz
      (normal Z) i (C r) x
    erw [op_eq Z i, op_eq Z i, scalar Z (C r) x, scalar Z (F.partialOp i (C r)) x,
      scalar Z (F.shift i (C r)), (F.shift_spec i).2.1, constantCoeff_C r] at h
    exact h
  commute i j x := by
    have h := (readEdge (pdCoord Z) (supportedStrat (F := F) Z).ε).op_commute
      (triangle Z) i j x
    erw [op_eq, op_eq, op_eq, op_eq] at h
    exact h
  quasiNilpotent := by exact quasi Z

/-- Differentiate the normalized edge. Horizontal maps are the same
linear maps, viewed over the original smooth ring. -/
@[expose] def pdDifferentiate (F : Frame) : Strat D(F) ⥤ F.Ordinary where
  obj := pdOrdinary F
  map f := ⟨(restrictScalars (vertexEquiv F).toRingHom).map f.hom,
    fun i x => edgeOperator_natural (pdCoefficient F i) f x⟩
  map_id _ := Ordinary.Hom.ext rfl
  map_comp _ _ := Ordinary.Hom.ext rfl

end Ordinary
end ClassicalSite

/-- Paper: Complete Theorem I.3.4.2.1, p. 92, citing GB Proposition
3.2.8 and Definition 6.1.4. Read the ordinary connection of an arbitrary
finite locally free crystal on the small crystalline site. -/
@[expose] def classicalConnection (F : Frame) : CrisLF(F.R) ⥤ F.Ordinary :=
  (classicalEquiv F.R).functor ⋙ ClassicalSite.pdDifferentiate F

end Masullo.Complete.Crystals
