module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.AdamsMap
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Tensor
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.DiagonalFlat
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Inverse
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Residue
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Tensor
import Masullo.PartII.Chapter3.PrimewiseComparison.Reduced
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.DeltaRing.Completion
import TauCeti.RingTheory.DeltaRing.TensorProduct
import TauCeti.RingTheory.Prismatic.Crystalline
import TauCeti.RingTheory.QuotSMulTop

/-! Complete II.3.8.2.5, p. 208. After p-completion, extension of scalars
along b takes the Adams diagonal to the completed PD envelopes over the
crystalline target. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison
namespace CrystallineTarget

open Crystalline CategoryTheory MvPolynomial TauCeti DeltaRing
open Interpolation.CrystallinePullback
open scoped Simplicial TensorProduct ChangeOfRings

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {N : Normalization G}
    {p : Nat.Primes} [Fact p.val.Prime]
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {D : Type u} [CommRing D] [DeltaRing p.val D] (S : CrystallineTarget N p D)
    (Z : MarkedDiagram N V p)

local notation "B" => CompletedBase G p
local notation "U(" T ")" => forget₂ (CommAlgCat T) (AlgCat T) ⋙ forget₂ (AlgCat T) (ModuleCat T)

/-- The D-algebra map D ⊗ Zₐ → Tₐ in simplicial degree a. -/
@[expose] def scalarAlg (hZ : Z.IsAdamsDiagonal) (a : SimplexCategory) :
    letI := S.b.toAlgebra
    D ⊗[B] Z.algebras.obj a →ₐ[D] (S.diagram V).obj a :=
  letI := S.b.toAlgebra
  letI := ((algebraMap D ((S.diagram V).obj a)).comp S.b).toAlgebra
  haveI : IsScalarTower B D ((S.diagram V).obj a) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : Z.algebras.obj a →ₐ[B] (S.diagram V).obj a :=
    { S.adamsMap Z hZ a with commutes' := S.adamsMap_base Z hZ a }
  Algebra.TensorProduct.lift (Algebra.ofId D _) g (fun _ _ => Commute.all _ _)

theorem scalarAlg_right (hZ : Z.IsAdamsDiagonal) (a : SimplexCategory) (x : Z.algebras.obj a) :
    letI := S.b.toAlgebra
    S.scalarAlg Z hZ a (1 ⊗ₜ[B] x) = S.adamsMap Z hZ a x := by
  let := S.b.toAlgebra
  let := ((algebraMap D ((S.diagram V).obj a)).comp S.b).toAlgebra
  have : IsScalarTower B D ((S.diagram V).obj a) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) _ _).trans ?_
  rw [map_one, one_mul]
  rfl

/-- The p-completion of D ⊗ Zₐ is the completed PD envelope over D. -/
theorem scalarAlg_completion (hZ : Z.IsAdamsDiagonal) (a : SimplexCategory) :
    letI := S.b.toAlgebra
    let U := D ⊗[B] Z.algebras.obj a
    let W := AdicCompletion (Ideal.span {(p.val : U)}) U
    ∃ e : W ≃ₐ[D] (S.diagram V).obj a, ∀ x, e (algebraMap U W x) = S.scalarAlg Z hZ a x := by
  let := S.b.toAlgebra
  let := (completedBase_delta N p).choose
  let := (Z.point a).delta
  let U := D ⊗[B] Z.algebras.obj a
  let J := Ideal.span {(p.val : U)}
  let W := AdicCompletion J U
  let T := (S.diagram V).obj a
  let j := algebraMap U W
  let i := (Algebra.TensorProduct.includeRight (R := B) (A := D) («B» := Z.algebras.obj a)).toRingHom
  have hs : IsDeltaMap p.val (algebraMap B D) := completedBase_deltaMap N S.regular S.b S.frobenius
  have hc : IsDeltaMap p.val (algebraMap B (Z.algebras.obj a)) := ⟨fun x =>
    (congrArg (algebraMap B _) ((completedBase_delta N p).choose_spec x)).trans
      ((Z.point a).base_delta x).symm⟩
  let := DeltaRing.tensorProduct p.val hs hc
  have hp : (p.val : U) ∈ J := Ideal.mem_span_singleton_self _
  let d := DeltaRing.adicCompletion hp
  let : DeltaRing p.val W := d
  have hj : IsDeltaMap p.val j := ⟨fun x => (delta_adicCompletion_algebraMap hp x).symm⟩
  have hd : IsDeltaMap p.val (algebraMap D W) := by
    rw [IsScalarTower.algebraMap_eq D U W]
    exact hj.comp (isDeltaMap_includeLeft_tensorProduct hs hc)
  have hi : IsDeltaMap p.val (j.comp i) := hj.comp (isDeltaMap_includeRight_tensorProduct hs hc)
  have hflat : Module.Flat B (Z.algebras.obj a) := adamsDiagonal_flat Z hZ a
  have hf : Module.Flat D U := Module.Flat.baseChange _ _ _
  have hu : IsRegular (p.val : U) := by
    have h : IsSMulRegular U (p.val : D) := Module.Flat.isSMulRegular_of_isRegular S.regular
    have h' : IsSMulRegular U (algebraMap D U (p.val : D)) := (isSMulRegular_algebraMap_iff U).mpr h
    rw [map_natCast] at h'
    exact isLeftRegular_iff_isRegular.mp h'
  have hwr : IsRegular (p.val : W) := by
    have h := hu.adicCompletion (r := (p.val : U))
    rwa [map_natCast] at h
  have hwc : IsAdicComplete (Ideal.span {(p.val : W)}) W := by
    have h : IsAdicComplete (J.map j) W :=
      (IsAdicComplete.map_algebraMap_iff J W).mpr (AdicCompletion.isAdicComplete
        (Submodule.fg_span_singleton _))
    simpa only [J, Ideal.map_span, Set.image_singleton, map_natCast] using h
  have hb (x : B) : (j.comp i) (algebraMap B _ x) = algebraMap D W (S.b x) := by
    rw [IsScalarTower.algebraMap_apply D U W]
    exact congrArg j (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := D)
      («B» := Z.algebras.obj a) (R := B) x).symm
  -- the two maps
  have hTc : IsAdicComplete (Ideal.span {(p.val : T)}) T := S.envelope_complete V a.len
  have hTr : IsLeftRegular (p.val : T) := S.envelope_regular V a.len
  obtain ⟨h, hh⟩ := S.envelope_lift Z hZ (algebraMap D W) hd a (j.comp i) hi.map_delta hb hwr.left
  have hhC (x : D) : h (algebraMap D T x) = algebraMap D W x := by
    rw [← S.poly_C V a.len x]
    exact (hh (C x)).trans (eval₂Hom_C _ _ _)
  have hhA (x : MvPolynomial (Fin (a.len+1) × V.generators) A) :
      h (S.adamsMap Z hZ a (Z.polynomialMap hZ a x)) = j (i (Z.polynomialMap hZ a x)) := by
    rw [adamsMap_poly]
    exact (hh _).trans (S.targetMap_map Z hZ (algebraMap D W) a (j.comp i) hb x)
  have hZC (x : A) : Z.polynomialMap hZ a (C x) = algebraMap B _ (toCompletedBase G p x) :=
    hZ.choose_spec.1 a x
  have hhZ : h.comp (S.adamsMap Z hZ a) = j.comp i := by
    apply S.adams_ext Z hZ (algebraMap D W) hd hwr.left a ((j.comp i).comp (Z.polynomialMap hZ a))
    · exact fun x => (congrArg (j.comp i) (hZC x)).trans (hb _)
    · intro k
      change DeltaRing.frobenius p.val W ((j.comp i) _) = (j.comp i) _ ^ p.val
      rw [← hi.map_frobenius, polynomial_frobenius, map_pow]
    · exact fun x => (congrArg (j.comp i) (hZC x)).trans (hb _)
    · exact hhA
  let m := S.scalarAlg Z hZ a
  have hmap : J.map m.toRingHom ≤ Ideal.span {(p.val : T)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let k : W →+* T := AdicCompletion.liftOfComplete m.toRingHom hmap
  have hk (x : U) : k (j x) = m x := AdicCompletion.liftOfComplete_algebraMap m.toRingHom hmap x
  have hkC (x : D) : k (algebraMap D W x) = algebraMap D T x := by
    rw [IsScalarTower.algebraMap_apply D U W]
    exact (hk _).trans (m.commutes x)
  have hkh : k.comp h = RingHom.id T := by
    apply S.envelope_hom_ext a hTr
    intro x
    have he : (k.comp h).comp (S.poly V a.len) = S.poly V a.len := by
      apply MvPolynomial.ringHom_ext
      · intro x
        rw [RingHom.comp_apply, poly_C]
        exact (congrArg k (hhC x)).trans (hkC x)
      · intro v
        refine (congrArg k ((hh (X v)).trans (eval₂Hom_X' _ _ _))).trans ?_
        refine (hk _).trans ((S.scalarAlg_right Z hZ a _).trans ?_)
        rw [adamsMap_poly, coordinates_X]
    exact RingHom.congr_fun he x
  have hhk : h.comp k = RingHom.id W := by
    have hle (g : W →+* W) : (J.map j).map g ≤ Ideal.span {(p.val : W)} := by
      rw [Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
    apply AdicCompletion.ringHom_ext (I := J) (J := Ideal.span {(p.val : W)})
      (Submodule.fg_span_singleton _)
    · exact Ideal.map_le_iff_le_comap.mp (hle _)
    · exact Ideal.map_le_iff_le_comap.mp (hle _)
    · apply Algebra.TensorProduct.ringHom_ext
      · apply RingHom.ext
        intro x
        change h (k (j (algebraMap D U x))) = j (algebraMap D U x)
        rw [← IsScalarTower.algebraMap_apply D U W, hkC, hhC]
      · apply RingHom.ext
        intro x
        change h (k (j (i x))) = j (i x)
        rw [hk]
        exact (congrArg h (S.scalarAlg_right Z hZ a x)).trans (RingHom.congr_fun hhZ x)
  let e : W ≃+* T := RingEquiv.ofRingHom k h hkh hhk
  exact ⟨AlgEquiv.ofCommutes e hkC, hk⟩

/-- Extension of scalars of the Adams diagonal maps to the cosimplicial
completed PD envelopes. -/
@[expose] def scalarMap (hZ : Z.IsAdamsDiagonal) :
    (Z.algebras ⋙ U(B)) ⋙ ModuleCat.extendScalars.{u,u,u} S.b ⟶ S.diagram V ⋙ U(D) where
  app a :=
    letI := S.b.toAlgebra
    ModuleCat.ofHom (X := D ⊗[B] Z.algebras.obj a) (Y := (S.diagram V).obj a)
      (S.scalarAlg Z hZ a).toLinearMap
  naturality a c θ := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    exact (S.scalarAlg_right Z hZ c _).trans ((S.adamsMap_natural Z hZ θ x).trans
      (congrArg ((S.diagram V).map θ).hom (S.scalarAlg_right Z hZ a x)).symm)

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The comparison with the
completed PD envelopes is an isomorphism modulo p in every degree. -/
theorem scalarMap_isIso (hZ : Z.IsAdamsDiagonal) (a : SimplexCategory) :
    IsIso ((scalarReduction (p.val : D)).map ((S.scalarMap Z hZ).app a)) := by
  let := S.b.toAlgebra
  let U := D ⊗[B] Z.algebras.obj a
  let W := AdicCompletion (Ideal.span {(p.val : U)}) U
  obtain ⟨e, he⟩ := S.scalarAlg_completion Z hZ a
  let l : ModuleCat.of D U ⟶ ModuleCat.of D W :=
    ModuleCat.ofHom (IsScalarTower.toAlgHom D U W).toLinearMap
  let t : ModuleCat.of D W ≅ ModuleCat.of D ((S.diagram V).obj a) := e.toLinearEquiv.toModuleIso
  have h : (S.scalarMap Z hZ).app a = l ≫ t.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun x => (he x).symm
  have hl : IsIso ((scalarReduction (p.val : D)).map l) :=
    completion_reduction_isIso (S := D) (U := U) p.val
  have h' : (scalarReduction (p.val : D)).map ((S.scalarMap Z hZ).app a) =
      (scalarReduction (p.val : D)).map l ≫ (scalarReduction (p.val : D)).map t.hom :=
    (congrArg _ h).trans (CategoryTheory.Functor.map_comp _ _ _)
  rw [h']
  exact IsIso.comp_isIso' hl (((scalarReduction (p.val : D)).mapIso t).isIso_hom)

end CrystallineTarget
end Masullo.ADIV.PrimeComparison
