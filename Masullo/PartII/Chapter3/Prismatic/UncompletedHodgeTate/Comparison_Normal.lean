module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Points
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Normal_Imports

/-! Complete, Lemma II.3.1.2.1, pp. 173–174. The first variation of a divided
equation is affine linear in the displacement. Its linear part annihilates
diagonal tangent translations by the chain rule. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison.Displacements
open CategoryTheory AlgebraicTopology ADII.Hab ADII.Hab.TangentNerve
open ADII.Hab.PowerDescent ADII.ToricPresentation KaehlerDifferential MvPolynomial
open scoped TensorProduct Simplicial ChangeOfRings

variable {V K D B : Type} [CommRing V] [CommRing K] [Algebra V K]
  [CommRing D] [CommRing B] [Algebra D B] {g : V →+* D} {t : V} {d : ℕ}
  {Z : PolynomialNerve V K d} {L : ChartLift B g t} {x : Fin d → L.U}
  (F : Displacements Z L x) (v : Fin d → Ω[B⁄D]) (i : ℕ)

local notation "u" => algebraMap V (ChartLift.U L) t
local notation "T" => tangent B v
local notation "Y" => Fin (i+1) → Fin d → ChartLift.U L
local notation "W" => Fin (i+1) → Fin d → B
local notation "O" => SymmetricAlgebra B (Module.Dual B ((W) ⧸ diagonal (T) i))

private def reduced (y : Y) : W := fun j k => L.reduce (y j k)
private def atOrigin (z : Z.ring i) : B := L.reduce (F.eval i 0 z)

private def LinearTerm (z : Z.ring i) (l : Module.Dual B (W)) : Prop :=
  (∀ y : Y, ∃ w, F.eval i y z = F.eval i 0 z + u * w ∧ L.reduce w = l (reduced (L := L) i y)) ∧
    ∀ q : Module.Dual B Ω[B⁄D], l (fun _ => tangent B v q) =
      q (KaehlerDifferential.D D B (F.atOrigin i z))

private theorem linear_add {z z' : Z.ring i} {l l' : Module.Dual B (W)}
    (h : F.LinearTerm v i z l) (h' : F.LinearTerm v i z' l') :
    F.LinearTerm v i (z+z') (l+l') := by
  constructor
  · intro y
    obtain ⟨w,hw,hw'⟩ := h.1 y
    obtain ⟨a,ha,ha'⟩ := h'.1 y
    refine ⟨w+a, ?_, by rw [map_add, hw', ha', LinearMap.add_apply]⟩
    rw [map_add, map_add, hw, ha, mul_add, add_add_add_comm]
  · intro q
    rw [LinearMap.add_apply, h.2, h'.2]
    simp only [atOrigin, map_add]

private theorem linear_mul {z z' : Z.ring i} {l l' : Module.Dual B (W)}
    (h : F.LinearTerm v i z l) (h' : F.LinearTerm v i z' l') :
    F.LinearTerm v i (z*z') (F.atOrigin i z • l' + F.atOrigin i z' • l) := by
  constructor
  · intro y
    obtain ⟨w,hw,hw'⟩ := h.1 y
    obtain ⟨a,ha,ha'⟩ := h'.1 y
    refine ⟨F.eval i 0 z * a + F.eval i 0 z' * w + u * w * a, ?_, ?_⟩
    · rw [map_mul, map_mul, hw, ha]
      ring
    · have ht : L.reduce (u) = 0 := (L.kernel _).mpr dvd_rfl
      simp only [map_add, map_mul, hw', ha', ht, zero_mul, add_zero, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, atOrigin]
  · intro q
    simp only [LinearMap.add_apply, LinearMap.smul_apply, h.2, h'.2]
    simp only [atOrigin, map_mul, Derivation.leibniz, map_add, map_smul]

private theorem linear_var (hv : ∀ j, v j = KaehlerDifferential.D D B (L.reduce (x j)))
    (k : Fin ((i+1)*d)) :
    F.LinearTerm v i ⟨X k,Z.hasX i k⟩
      ((LinearMap.proj (finProdFinEquiv.symm k).2 : (Fin d → B) →ₗ[B] B).comp
        (LinearMap.proj (finProdFinEquiv.symm k).1 : (W) →ₗ[B] (Fin d → B))) := by
  constructor
  · intro y
    refine ⟨y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, ?_, rfl⟩
    rw [F.variable_value, F.variable_value, Pi.zero_apply, Pi.zero_apply, mul_zero, add_zero]
  · intro q
    change tangent B v q _ = _
    rw [tangent_apply, hv, atOrigin, F.variable_value, Pi.zero_apply, Pi.zero_apply, mul_zero, add_zero]

private def integralPolynomial : MvPolynomial (Fin ((i+1)*d)) V →ₐ[V] Z.ring i :=
  aeval (fun j => (⟨X j,Z.hasX i j⟩ : Z.ring i))

private theorem linear_polynomial (hv : ∀ j, v j = KaehlerDifferential.D D B (L.reduce (x j)))
    (p : MvPolynomial (Fin ((i+1)*d)) V) :
    ∃ l, F.LinearTerm v i (integralPolynomial (Z := Z) i p) l := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [integralPolynomial, aeval_C]
    refine ⟨0, fun y => ⟨0, ?_, map_zero _⟩, fun q => ?_⟩
    · rw [AlgHom.commutes, AlgHom.commutes, mul_zero, add_zero]
    · rw [atOrigin, AlgHom.commutes, L.scalar, Derivation.map_algebraMap, map_zero, LinearMap.zero_apply]
  | add p q hp hq =>
    obtain ⟨l,hl⟩ := hp
    obtain ⟨m,hm⟩ := hq
    rw [map_add]
    exact ⟨_, F.linear_add v i hl hm⟩
  | mul_X p k hp =>
    obtain ⟨l,hl⟩ := hp
    rw [map_mul]
    have he : integralPolynomial (Z := Z) i (X k) = ⟨X k,Z.hasX i k⟩ := aeval_X _ k
    rw [he]
    exact ⟨_, F.linear_mul v i hl (F.linear_var v i hv k)⟩

private def Values (z : Z.ring i) (p : O) : Prop :=
  ∀ y : Y, value ((diagonal (T) i).mkQ (reduced (L := L) i y)) p = L.reduce (F.eval i y z)

private theorem value_divided (hv : ∀ j, v j = KaehlerDifferential.D D B (L.reduce (x j)))
    (z : Z.ring i) (p : MvPolynomial (Fin ((i+1)*d)) V)
    (he : algebraMap V (Z.ring i) t * z = integralPolynomial (Z := Z) i p) :
    ∃ b, F.Values v i z b := by
  obtain ⟨l,hl⟩ := F.linear_polynomial v i hv p
  rw [← he] at hl
  have ht : L.reduce (u) = 0 := (L.kernel _).mpr dvd_rfl
  have hle : diagonal (T) i ≤ LinearMap.ker l := by
    rintro _ ⟨q,rfl⟩
    refine LinearMap.mem_ker.mpr ((hl.2 q).trans ?_)
    rw [atOrigin, map_mul, AlgHom.commutes, map_mul, ht, zero_mul, map_zero, map_zero]
  let m := (diagonal (T) i).liftQ l hle
  refine ⟨algebraMap B _ (F.atOrigin i z) + SymmetricAlgebra.ι B _ m, fun y => ?_⟩
  obtain ⟨w,hw,hw'⟩ := hl.1 y
  rw [map_mul, AlgHom.commutes, map_mul, AlgHom.commutes, ← mul_add] at hw
  rw [map_add, AlgHom.commutes, value_ι, L.regular hw, map_add, hw']
  rfl

private theorem polynomial_val (p : MvPolynomial (Fin ((i+1)*d)) V) :
    (integralPolynomial (Z := Z) i p).val = MvPolynomial.map (algebraMap V K) p := by
  induction p using MvPolynomial.induction_on with
  | C v => rw [integralPolynomial, aeval_C, map_C]; rfl
  | add p q hp hq => rw [map_add, Subalgebra.coe_add, map_add, hp, hq]
  | mul_X p k hp =>
    have he : integralPolynomial (Z := Z) i (X k) = ⟨X k,Z.hasX i k⟩ := aeval_X _ k
    rw [map_mul, Subalgebra.coe_mul, map_mul, hp, he, map_X]

private theorem value_exists (hv : ∀ j, v j = KaehlerDifferential.D D B (L.reduce (x j)))
    (z : Z.ring i) : ∃ b, F.Values v i z b := by
  let P (a : MvPolynomial (Fin ((i+1)*d)) K) : Prop :=
    ∃ hz : a ∈ Z.ring i, ∃ b, F.Values v i ⟨a,hz⟩ b
  suffices P z.val from this.choose_spec
  obtain ⟨s,hs,hf⟩ := (F.divided i).generates
  have hz : z.val ∈ Algebra.adjoin V (Set.range X ∪ s) := hs ▸ z.property
  generalize z.val = w at hz ⊢
  induction hz using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨j,rfl⟩|h
    · refine ⟨Z.hasX i j, algebraMap B _ (L.reduce (x (finProdFinEquiv.symm j).2)), fun y => ?_⟩
      have ht : L.reduce (u) = 0 := (L.kernel _).mpr dvd_rfl
      rw [AlgHom.commutes, F.variable_value, map_add, map_mul, ht, zero_mul, add_zero]
      rfl
    · obtain ⟨p,hp,-⟩ := hf a h
      have ha : a ∈ Z.ring i := by rw [hs]; exact Algebra.subset_adjoin (Or.inr h)
      refine ⟨ha, F.value_divided v i hv _ p (Subtype.ext ?_)⟩
      exact hp.trans (polynomial_val (Z := Z) i p).symm
  | algebraMap c =>
    refine ⟨(Z.ring i).algebraMap_mem c, algebraMap B _ (L.reduce (algebraMap V L.U c)), fun y => ?_⟩
    exact (AlgHom.commutes _ _).trans (congrArg L.reduce ((F.eval i y).commutes c).symm)
  | add a b _ _ ha hb =>
    obtain ⟨ha,p,hp⟩ := ha
    obtain ⟨hb,q,hq⟩ := hb
    refine ⟨(Z.ring i).add_mem ha hb,p+q, fun y => ?_⟩
    rw [map_add, hp y, hq y, ← map_add, ← map_add]
    rfl
  | mul a b _ _ ha hb =>
    obtain ⟨ha,p,hp⟩ := ha
    obtain ⟨hb,q,hq⟩ := hb
    refine ⟨(Z.ring i).mul_mem ha hb,p*q, fun y => ?_⟩
    rw [map_mul, hp y, hq y, ← map_mul, ← map_mul]
    rfl


variable [Algebra ℚ B] [Module.Projective B Ω[B⁄D]] [Module.Finite B Ω[B⁄D]]

/-- At each degree there is a linear map to functions on the tangent quotient.
Its value is obtained by displacing the lifted labels, then reducing. -/
theorem normal_coordinates (hv : ∀ j, v j = KaehlerDifferential.D D B (L.reduce (x j)))
    (hs : Submodule.span B (Set.range v) = ⊤) :
    ∃ a : (ModuleCat.extendScalars g).obj (Z.modules.obj ⦋i⦌) →ₗ[D] O,
      ∀ (y : Y) (z : Z.ring i), value ((diagonal (T) i).mkQ (fun j k => L.reduce (y j k)))
        (a ((1 : D) ⊗ₜ[V,g] z)) = L.reduce (F.eval i y z) := by
  choose b hb using F.value_exists v i hv
  have he (z : Z.ring i) (y : Y) :
      value ((diagonal (T) i).mkQ (fun j k => L.reduce (y j k))) (b z) =
        L.reduce (F.eval i y z) := hb z y
  let X := Z.modules.obj ⦋i⦌
  let R := ModuleCat.of D (O)
  let : Module V (O) := Module.compHom (O) g
  let : Module V R := Module.compHom R g
  let f : X ⟶ (ModuleCat.restrictScalars g).obj R := ModuleCat.ofHom
    { toFun := b
      map_add' := fun z w => by
        apply point_ext (L := L) v hs i
        intro y
        change value ((diagonal (T) i).mkQ (fun j k => L.reduce (y j k))) (b ((z : Z.ring i) + (w : Z.ring i))) =
          value ((diagonal (T) i).mkQ (fun j k => L.reduce (y j k))) (b z + b w)
        rw [he, map_add, map_add, map_add, he, he]
      map_smul' := fun c z => by
        apply point_ext (L := L) v hs i
        intro y
        change value ((diagonal (T) i).mkQ (fun j k => L.reduce (y j k))) (b (c • (z : Z.ring i))) =
          value ((diagonal (T) i).mkQ (fun j k => L.reduce (y j k))) (g c • b z)
        rw [he, map_smul, Algebra.smul_def, map_mul, L.scalar, ← IsScalarTower.algebraMap_smul B,
          map_smul, he, smul_eq_mul] }
  let e := (ModuleCat.extendRestrictScalarsAdj g).homEquiv X R
  refine ⟨(e.symm f).hom, fun y z => ?_⟩
  have h : e.symm f ((1 : D) ⊗ₜ[V,g] z) = b z :=
    ConcreteCategory.congr_hom (e.apply_symm_apply f) z
  exact (congrArg (value ((diagonal (T) i).mkQ (fun j k => L.reduce (y j k)))) h).trans (he z y)

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison.Displacements
