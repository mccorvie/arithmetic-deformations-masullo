module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Comparison

/-!
# The universal property over the adic base field

The structural morphism to Spa(K,𝒪[K]) is determined by pullback of
scalars. For a fixed structural morphism on the source the representing
bijection is with algebra homomorphisms. Incomplete presentations of the
test affinoid are handled by the completion isomorphism.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti Huber ValuationSpectrum CategoryTheory Topology Filter
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The base analytic affinoid. -/
@[expose] def ground (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] := Test.ofStrong (base K)

namespace Test

/-- The inverse identification for maps between complete affinoids. -/
theorem map_pull {B C : Test} (f : B.space ⟶ C.space) : map (pull f) = f :=
  AdicSpace.comapOfPair_ofPairHomEquiv C.sheaf B.sheaf f

/-- Complete any sheafy presentation of the test space. -/
@[expose] def completed {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsHuberRing D] (S : Pair D)
    (h : IsSheafyForEveryPresentation S.plus) : Test where
  R := UniformSpace.Completion D
  pair := S.completion
  sheaf := by
    rw [Pair.completion_plus]
    exact (isSheafyForEveryPresentation_completionPlus_iff S.isRingOfIntegralElements).mpr h

end Test

namespace Presentation

variable {A D : Type} [CommRing A] [Algebra K A] [CommRing D] [Algebra K D]
  (P : Presentation K A) (Q : Presentation K D) {B : Test}

private theorem structure_exists :
    ∃ p : P.affine ⟶ (ground K).space, ∀ {B : Test} (f : B.space ⟶ P.affine) (x : K),
      (Test.pull (f ≫ p)).toRingHom x = P.functions f (algebraMap K A x) := by
  choose a ha using fun n => P.point_over n
  let b (n : ℕ) : (P.chart n).space ⟶ (ground K).space := Test.map (a n)
  have hb (n : ℕ) : Test.pull (b n) = a n := Test.pull_map _
  have h (i j) (hij : i ≤ j) : P.transition hij ≫ b j = b i := by
    apply Test.pull_injective
    rw [Test.pull_comp]
    apply Pair.Hom.ext
    apply RingHom.ext
    intro x
    rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply]
    have h' (n : ℕ) : (Test.pull (b n)).toRingHom x = P.point n (algebraMap K A x) :=
      (congrArg (fun z : Pair.Hom (ground K).pair (P.chart n).pair => z.toRingHom x)
        (hb n)).trans (ha n x).symm
    rw [h', h']
    exact DFunLike.congr_fun (P.eval_transition hij) _
  obtain ⟨p, hp⟩ := P.descend b h
  refine ⟨p, ?_⟩
  intro B f x
  obtain ⟨n, g, rfl⟩ := P.factor f
  rw [Category.assoc, hp, Test.pull_comp, Pair.Hom.toRingHom_comp, functions_incl]
  exact congrArg (Test.pull g).toRingHom ((congrArg
    (fun z : Pair.Hom (ground K).pair (P.chart n).pair => z.toRingHom x)
    (hb n)).trans (ha n x).symm)

/-- The structural map to the adic spectrum of the base field. -/
def projection : P.affine ⟶ (ground K).space := P.structure_exists.choose

theorem projection_apply (f : B.space ⟶ P.affine) (x : K) :
    (Test.pull (f ≫ P.projection)).toRingHom x = P.functions f (algebraMap K A x) :=
  P.structure_exists.choose_spec f x

theorem map_projection (u : A →ₐ[K] D) : P.map Q u ≫ P.projection = Q.projection := by
  apply Q.ext
  intro n
  apply Test.pull_injective
  apply Pair.Hom.ext
  apply RingHom.ext
  intro x
  rw [← Category.assoc]
  refine (P.projection_apply _ x).trans (Eq.trans ?_ (Q.projection_apply _ x).symm)
  rw [functions_map, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  exact congrArg (Q.functions (Q.incl n)) (u.commutes x)

/-- The relative universal property, with the scalar map on the test fixed. -/
def algHomEquiv (B : Test) [Algebra K B.R] (c : Pair.Hom (base K) B.pair)
    (hc : c.toRingHom = algebraMap K B.R) :
    {f : B.space ⟶ P.affine // f ≫ P.projection = Test.map c} ≃ (A →ₐ[K] B.R) where
  toFun f :=
    { P.functions f.val with
      commutes' := fun k => by
        have he : Test.pull (f.val ≫ P.projection) = c :=
          (congrArg Test.pull f.property).trans (Test.pull_map _)
        exact (P.projection_apply _ k).symm.trans (DFunLike.congr_fun
          ((congrArg Pair.Hom.toRingHom he).trans hc) k) }
  invFun φ := by
    have ho : OverField (K := K) B φ.toRingHom :=
      ⟨c, fun x => (φ.commutes x).trans (DFunLike.congr_fun hc.symm x)⟩
    let f := (P.universal _ ho).choose
    have he : P.functions f = φ.toRingHom := (P.universal _ ho).choose_spec.1
    refine ⟨f, Test.pull_injective ?_⟩
    refine Eq.trans ?_ (Test.pull_map (C := ground K) (B := B) c).symm
    apply Pair.Hom.ext
    refine RingHom.ext fun k => ?_
    exact (P.projection_apply f k).trans ((DFunLike.congr_fun he _).trans
      ((φ.commutes k).trans (DFunLike.congr_fun hc.symm k)))
  left_inv f :=
    Subtype.ext (P.functions_injective (P.universal _ (P.functions_over f.val)).choose_spec.1)
  right_inv φ := AlgHom.ext fun x => DFunLike.congr_fun (P.universal φ.toRingHom
    ⟨c, fun k => (φ.commutes k).trans (DFunLike.congr_fun hc.symm k)⟩).choose_spec.1 x

/-- For a sheafy affinoid given by a possibly incomplete pair the algebraic
functions take values in the completed coordinate ring. -/
def homEquivOfPair {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [IsHuberRing E] (S : Pair E)
    (h : IsSheafyForEveryPresentation S.plus) :
    (AdicSpace.ofPair S h ⟶ P.affine) ≃
      {φ : A →+* UniformSpace.Completion E // OverField (K := K) (Test.completed S h) φ} :=
  let e := @asIso _ _ _ _ _ (completion_isIso h (Test.completed S h).sheaf)
  (Iso.homCongr e.symm (Iso.refl P.affine)).trans (P.homEquiv (Test.completed S h))

end Presentation

end Masullo.Foundations.PrismaticSite.Analytification
