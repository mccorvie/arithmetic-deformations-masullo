module

public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite_Geometry
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace_Finite
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Sheafy
import TauCeti.RingTheory.Huber.TensorProduct.Finite.Etale
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-!
# Trace on the plus rings of finite étale Tate charts

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemma 4.10.
The completed tensor product is algebraic for a finite projective factor.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open CategoryTheory CategoryTheory.Limits TensorProduct AnalyticSite
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum

section Integral

private theorem integral_lift {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (P : Subring R) {x : B} (h : IsIntegral (P.map (algebraMap R B)) x) :
    letI : Algebra P B := ((algebraMap R B).comp P.subtype).toAlgebra
    IsIntegral P x := by
  let Q := P.map (algebraMap R B)
  let f : P →+* Q := ((algebraMap R B).comp P.subtype).codRestrict Q
    (fun a => ⟨a.val, a.property, rfl⟩)
  let := f.toAlgebra
  let : Algebra P B := ((algebraMap R B).comp P.subtype).toAlgebra
  have : IsScalarTower P Q B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral P Q := ⟨by
    rintro ⟨_, a, ha, rfl⟩
    exact isIntegral_algebraMap (x := (⟨a, ha⟩ : P))⟩
  exact isIntegral_trans x h

private theorem integral_trace {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Algebra.Etale R B] (P : Subring R)
    (hp : IsIntegrallyClosedIn P R) {x : B} (h : IsIntegral (P.map (algebraMap R B)) x) :
    finiteTrace R B x ∈ P := by
  let : Algebra P B := ((algebraMap R B).comp P.subtype).toAlgebra
  have : IsScalarTower P R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Subring.isIntegrallyClosedIn_iff.mp hp (finiteTrace_integral (integral_lift P h))

end Integral

variable {A B C D : TateChart.{0}}

/-- The homomorphism of the complete chart rings. -/
@[expose] def coord (f : B.space ⟶ A.space) : A.R →+* B.R :=
  (ofPairHomEquiv A.sheaf B.sheaf f).toRingHom

theorem coord_comp (f : B.space ⟶ A.space) (g : C.space ⟶ B.space) (x : A.R) :
    coord g (coord f x) = coord (g ≫ f) x := by
  erw [coord, coord, coord, ofPairHomEquiv_comp A.sheaf B.sheaf C.sheaf, Pair.Hom.toRingHom_comp]
  rfl

private def ringsIso (e : B.space ≅ A.space) : A.R ≃+* B.R where
  __ := coord e.hom
  invFun := coord e.inv
  left_inv x := by
    erw [coord_comp, e.inv_hom_id, coord, ofPairHomEquiv_id, Pair.Hom.toRingHom_id]
    rfl
  right_inv x := by
    change coord e.hom (coord e.inv x) = x
    erw [coord_comp, e.hom_inv_id, coord, ofPairHomEquiv_id, Pair.Hom.toRingHom_id]
    rfl

attribute [local instance] CompletedTensor.leftAlgebra in
private theorem tensor_iso {p : D.space ⟶ C.space} {q : D.space ⟶ B.space}
    {f : C.space ⟶ A.space} {g : B.space ⟶ A.space}
    (s : IsPullback p q f g) [IsStronglyNoetherian C.R] (hg : FiniteChart g) :
    letI := (coord f).toAlgebra
    letI := (coord g).toAlgebra
    letI := (coord p).toAlgebra
    ∃ e : C.R ⊗[A.R] B.R ≃ₐ[C.R] D.R, ∀ z, e (1 ⊗ₜ[A.R] z) = coord q z := by
  let φ := ofPairHomEquiv A.sheaf C.sheaf f
  let ψ := ofPairHomEquiv A.sheaf B.sheaf g
  let := φ.toRingHom.toAlgebra
  let := ψ.toRingHom.toAlgebra
  let := (coord p).toAlgebra
  have hf : φ.toRingHom = algebraMap A.R C.R := rfl
  have he : ψ.toRingHom = algebraMap A.R B.R := rfl
  have : IsAdicHom (algebraMap A.R C.R) :=
    IsAdicHom.of_isTateRing (f := φ.toRingHom) φ.continuous_toRingHom
  have ht : IsTopologicallyFiniteType (algebraMap A.R B.R) :=
    (Pair.Hom.IsFiniteEtale.isFinite hg).isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom
  have := ht.isAdicHom
  let U := C.pair.completedTensor A.R B.pair
  have hU := isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_left
    C.pair B.pair isStablySheafyRing_of_isStronglyNoetherian ht
  have : IsTateRing (CompletedTensor A.R C.R B.R) :=
    IsTateRing.of_continuous (φ := (Pair.completedTensor.inl A.R C.pair B.pair).toRingHom)
      (Pair.completedTensor.inl A.R C.pair B.pair).continuous_toRingHom
  let W : TateChart.{0} := { R := CompletedTensor A.R C.R B.R, pair := U, sheaf := hU }
  let l := comapOfPair C.sheaf hU (Pair.completedTensor.inl A.R C.pair B.pair)
  let r := comapOfPair B.sheaf hU (Pair.completedTensor.inr A.R C.pair B.pair)
  have h : IsPullback l r f g := by
    simpa only [φ, ψ, comapOfPair_ofPairHomEquiv A.sheaf C.sheaf f,
      comapOfPair_ofPairHomEquiv A.sheaf B.sheaf g] using!
      affinoid_isPullback A.sheaf C.sheaf B.sheaf hU φ ψ hf he
  have : Module.Finite A.R B.R := Pair.Hom.IsFiniteEtale.finite hg
  have : Algebra.Etale A.R B.R := Pair.Hom.IsFiniteEtale.etale hg
  have : Module.FinitePresentation A.R B.R := .of_finite_of_finitePresentation A.R B.R
  have : Module.Projective A.R B.R := Module.Flat.projective_of_finitePresentation
  have : IsModuleTopology A.R B.R := Pair.Hom.IsFiniteEtale.isModuleTopology hg
  have hn : IsNaturallyComplete C.R (C.R ⊗[A.R] B.R) := IsNaturallyComplete.of_projective
  let e := CompletedTensor.baseChangeEquiv A.R C.R B.R hn
  let j : D.space ≅ W.space := s.isoIsPullback _ _ h
  let a := ringsIso (A := W) (B := D) j
  have hl (x : C.R) : e (x ⊗ₜ[A.R] 1) = coord (A := C) (B := W) l x := by
    change _ = (ofPairHomEquiv C.sheaf hU l).toRingHom x
    unfold l
    rw [ofPairHomEquiv_comapOfPair, Pair.completedTensor.toRingHom_inl]
    exact e.eq_symm_apply.mp (CompletedTensor.baseChangeEquiv_symm_inl _ _ _ hn x).symm
  have hr (z : B.R) : e (1 ⊗ₜ[A.R] z) = coord (A := B) (B := W) r z := by
    change _ = (ofPairHomEquiv B.sheaf hU r).toRingHom z
    unfold r
    rw [ofPairHomEquiv_comapOfPair, Pair.completedTensor.toRingHom_inr]
    exact e.eq_symm_apply.mp (CompletedTensor.baseChangeEquiv_symm_inr _ _ _ hn z).symm
  refine ⟨AlgEquiv.ofCommutes (e.toRingEquiv.trans a) ?_, ?_⟩
  · intro x
    change coord (A := W) (B := D) j.hom (e (x ⊗ₜ[A.R] 1)) = coord p x
    erw [hl, coord_comp, IsPullback.isoIsPullback_hom_fst]
  · intro z
    change coord (A := W) (B := D) j.hom (e (1 ⊗ₜ[A.R] z)) = coord q z
    erw [hr, coord_comp, IsPullback.isoIsPullback_hom_snd]

/-- Generic fibre trace in the coordinates of a morphism of Tate charts. -/
def chartTrace {g : B.space ⟶ A.space} (hg : FiniteChart g) : B.R →+ A.R :=
  letI := (coord g).toAlgebra
  letI : Module.Finite A.R B.R := Pair.Hom.IsFiniteEtale.finite hg
  letI : Algebra.Etale A.R B.R := Pair.Hom.IsFiniteEtale.etale hg
  (finiteTrace A.R B.R).toAddMonoidHom

/-- The chart trace is the finite projective trace in the given algebra structure. -/
theorem chartTrace_apply {g : B.space ⟶ A.space} (hg : FiniteChart g) (z : B.R) :
    letI := (coord g).toAlgebra
    letI : Module.Finite A.R B.R := Pair.Hom.IsFiniteEtale.finite hg
    letI : Algebra.Etale A.R B.R := Pair.Hom.IsFiniteEtale.etale hg
    chartTrace hg z = finiteTrace A.R B.R z := by
  rfl

theorem chartTrace_one {g : B.space ⟶ A.space} (hg : FiniteChart g) {n : ℕ}
    (h : letI := (coord g).toAlgebra
         Module.rankAtStalk (R := A.R) B.R = n) : chartTrace hg 1 = n := by
  let := (coord g).toAlgebra
  have : Module.Finite A.R B.R := Pair.Hom.IsFiniteEtale.finite hg
  have : Algebra.Etale A.R B.R := Pair.Hom.IsFiniteEtale.etale hg
  exact finiteTrace_one (B := B.R) (R := A.R) h

theorem chartTrace_mem {g : B.space ⟶ A.space} (hg : FiniteChart g)
    {z : B.R} (hz : z ∈ B.pair.plus) : chartTrace hg z ∈ A.pair.plus := by
  let := (coord g).toAlgebra
  have : Module.Finite A.R B.R := Pair.Hom.IsFiniteEtale.finite hg
  have : Algebra.Etale A.R B.R := Pair.Hom.IsFiniteEtale.etale hg
  rw [Pair.Hom.IsFiniteEtale.plus_eq hg, Subalgebra.mem_toSubring, mem_integralClosure_iff] at hz
  exact integral_trace (B := B.R) A.pair.plus A.pair.isRingOfIntegralElements.isIntegrallyClosedIn hz

theorem chartTrace_proj {g : B.space ⟶ A.space} (hg : FiniteChart g) (z : B.R) (x : A.R) :
    chartTrace hg (z * coord g x) = chartTrace hg z * x := by
  let := (coord g).toAlgebra
  have : Module.Finite A.R B.R := Pair.Hom.IsFiniteEtale.finite hg
  have : Algebra.Etale A.R B.R := Pair.Hom.IsFiniteEtale.etale hg
  rw [mul_comm, mul_comm _ x]
  exact (finiteTrace A.R B.R).map_smul x z

theorem chartTrace_change {p : D.space ⟶ C.space} {q : D.space ⟶ B.space}
    {f : C.space ⟶ A.space} {g : B.space ⟶ A.space}
    (s : IsPullback p q f g) [IsStronglyNoetherian C.R] (hg : FiniteChart g)
    (hp : FiniteChart p) (z : B.R) :
    chartTrace hp (coord q z) = coord f (chartTrace hg z) := by
  let := (coord f).toAlgebra
  let := (coord g).toAlgebra
  let := (coord p).toAlgebra
  have : Module.Finite A.R B.R := Pair.Hom.IsFiniteEtale.finite hg
  have : Algebra.Etale A.R B.R := Pair.Hom.IsFiniteEtale.etale hg
  have : Module.Finite C.R D.R := Pair.Hom.IsFiniteEtale.finite hp
  have : Algebra.Etale C.R D.R := Pair.Hom.IsFiniteEtale.etale hp
  obtain ⟨e, h⟩ := tensor_iso s hg
  rw [← h z]
  exact (finiteTrace_change e z).symm

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
