module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SymbolReduction
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.OrderedSymbols_Imports

/-! Complete Theorem I.3.1.4.1, p. 80. Ordered evaluation of the cleared symbols at q = 1. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower.Symbols
open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial
open Masullo.ADII.Scholze
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "B[" A "]" => common habiroData A
local notation "G[" f "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℕ))

namespace IntegralNerve
open AlgebraicTopology TaylorNerve
local notation "F" => emptyFrame
local notation "H" => algebraMap S Habiro h
local notation "J(" B ")" => Ideal.span {algebraMap Habiro (CommAlgCat.carrier B) H}
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat ℤ : Type 1)

section Residues
variable {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) (M : ModuleCat.{0} R)

/-- Scalar extension at a surjective ring map with principal kernel. -/
theorem residue_exact {r : R}
    (hφ : Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {r}) :
    Function.Surjective ((ModuleCat.extendRestrictScalarsAdj φ).unit.app M) ∧
      ∀ x, (ModuleCat.extendRestrictScalarsAdj φ).unit.app M x = 0 ↔ ∃ y : M, x = r • y := by
  let := φ.toAlgebra
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R T) hφ.1
  let v := e.symm.toLinearEquiv.rTensor M ≪≫ₗ TensorProduct.quotTensorEquivQuotSMul M _
  have hv (x : M) : v (1 ⊗ₜ[R] x) = Submodule.Quotient.mk x := by
    change TensorProduct.quotTensorEquivQuotSMul M _ (e.symm.toLinearEquiv.rTensor M (1 ⊗ₜ[R] x)) = _
    rw [LinearEquiv.rTensor_tmul, AlgEquiv.toLinearEquiv_apply, map_one,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  refine ⟨TensorProduct.mk_surjective R M T hφ.1, fun x => ?_⟩
  change (1 : T) ⊗ₜ[R] x = 0 ↔ _
  rw [← v.injective.eq_iff, hv, map_zero, Submodule.Quotient.mk_eq_zero]
  change x ∈ RingHom.ker φ • (⊤ : Submodule R M) ↔ _
  rw [hφ.2, Submodule.ideal_span_singleton_smul]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy.symm⟩⟩

variable {M} {Z : ModuleCat.{0} ℤ}
private theorem identify {Y : ModuleCat.{0} ℤ} (p : M →ₗ[ℤ] Y) (q : M →ₗ[ℤ] Z)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (he : ∀ x, p x = 0 ↔ q x = 0) :
    ∃ e : Y ≅ Z, ∀ x, e.hom (p x) = q x := by
  have hker : LinearMap.ker p ≤ LinearMap.ker q := fun x hx => (he x).mp hx
  let g := p.liftOfSurjective hp ⟨q, hker⟩
  have hg (x : M) : g (p x) = q x := LinearMap.equivOfSurjective_apply hp hker
  have hi : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).mpr fun y hy => ?_
    obtain ⟨x, rfl⟩ := hp y
    exact (he x).mpr ((hg x).symm.trans hy)
  have hs : Function.Surjective g := fun z => by
    obtain ⟨x, rfl⟩ := hq z
    exact ⟨p x, hg x⟩
  exact ⟨(LinearEquiv.ofBijective g ⟨hi, hs⟩).toModuleIso, hg⟩

end Residues

private def integralMap {M Z : Type} [AddCommGroup M] [AddCommGroup Z]
    [Module ℤ M] [Module ℤ Z] (l : M →+ Z) : M →ₗ[ℤ] Z where
  toFun := l
  map_add' := l.map_add
  map_smul' n x := by
    simpa only [Int.cast_id, RingHom.id_apply] using map_intCast_smul l ℤ ℤ n x

private theorem quotientIso (A : SmoothZ) (a : SimplexCategory) :
    let B := (RelativeNerve.nerve F (overInt A)).obj a
    ∃ e : (specialize aug).obj B ≅ ((RelativeTotal.specialModules F).obj (overInt A)).obj a,
      ∀ x : B, e.hom (residue aug (ModuleCat.of Habiro B) x) = Ideal.Quotient.mk J(B) x := by
  intro B
  let M := ModuleCat.of Habiro B
  let Z := ((RelativeTotal.specialModules F).obj (overInt A)).obj a
  let l : M →+ Z := (Ideal.Quotient.mk J(B)).toAddMonoidHom
  let q : M →ₗ[ℤ] Z := integralMap l
  obtain ⟨hp,hk⟩ := residue_exact aug M aug_quotient
  refine identify (M := M) (Z := Z) (Y := (specialize aug).obj B) (residue aug M) q hp (fun x => ?_) ?_
  · exact Ideal.Quotient.mk_surjective (I := J(B)) x
  intro x
  refine (hk x).trans ?_
  change (∃ y : B, (x : B) = H • y) ↔ Ideal.Quotient.mk J(B) x = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  simp only [Algebra.smul_def]
  rfl

private def specialIso (A : SmoothZ) : B[A] ⋙ specialize aug ≅
    (RelativeTotal.specialModules F).obj (overInt A) :=
  Functor.isoWhiskerRight (nerveIso A) (specialize aug) ≪≫
    NatIso.ofComponents (fun a =>
      (quotientIso A a).choose) (by
        intro a b θ
        let X := RelativeNerve.nerve F (overInt A)
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y
        obtain ⟨x, rfl⟩ := (residue_exact aug (ModuleCat.of Habiro (X.obj a)) aug_quotient).1 y
        have he := residue_map aug ((Taylor.underlying).map (X.map θ)) x
        refine (congrArg (quotientIso A b).choose.hom he).trans ?_
        refine ((quotientIso A b).choose_spec ((X.map θ) x)).trans ?_
        exact (congrArg (((RelativeTotal.specialModules F).obj (overInt A)).map θ)
          ((quotientIso A a).choose_spec x).symm))

private def cochainIso (A : SmoothZ) : G[aug].obj (totalComplex habiroData A) ≅
    (Alt).obj ((RelativeTotal.specialModules F).obj (overInt A)) :=
  (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
    (ModuleCat.extendScalars aug)).app (cosimplicialModule habiroData A) ≪≫
      (Alt).mapIso (specialIso A)

private theorem cochain_apply (A : SmoothZ) (m : ℕ) (x : (B[A]).obj ⦋m⦌) :
    (cochainIso A).hom.f m (residue aug ((totalComplex habiroData A).X m) x) =
      Ideal.Quotient.mk J((RelativeNerve.nerve F (overInt A)).obj ⦋m⦌)
        (((nerveIso A).hom.app ⦋m⦌).hom x) := by
  have he := residue_map aug ((Taylor.underlying).map ((nerveIso A).hom.app ⦋m⦌)) x
  exact (congrArg (quotientIso A ⦋m⦌).choose.hom he).trans
    ((quotientIso A ⦋m⦌).choose_spec _)

open SpecialComparison
open Masullo.ADIV.PrimeComparison.HodgeTateCup (ordered_edge_product)

private def ordered (A : SmoothZ) : G[aug].obj (totalComplex habiroData A) ⟶ deRham.obj A :=
  (cochainIso A).hom ≫ (Alt).map ((moduleComparison F).app (overInt A)) ≫
    (alternatingForms F).app (overInt A)

private theorem ordered_quasiIso (A : SmoothZ) : QuasiIso (ordered A) :=
  quasiIso_comp _ _ (hφ := quasiIso_of_isIso (cochainIso A).hom)
    (hφ' := quasiIso_comp _ _ (hφ := alternating_quasiIso F (overInt A))
      (hφ' := (vertical F (overInt A)).alternating_quasiIso (vertical_poincare F (overInt A))))

private theorem labelValue (A : SmoothZ) (p : Nat.Primes) (m : ℕ) (j : Fin (m+1)) (x : A.obj) :
    let Z := (RelativeNerve.nerve F (overInt A)).obj ⦋m⦌
    (((comparison F).app (overInt A)).app ⦋m⦌).hom (Ideal.Quotient.mk J(Z)
      (((nerveIso A).hom.app ⦋m⦌).hom (coord A j x ^ p.val))) =
        vertex F (overInt A) ⦋m⦌ j (x ^ p.val) := by
  intro Z
  rw [labelPow, map_pow]
  let g := (((comparison F).app (overInt A)).app ⦋m⦌).hom
  exact (map_pow g (SpecialComparison.label F (overInt A) m j x) p.val).trans
    ((congrArg (· ^ p.val) (comparison_label F (overInt A) j x)).trans
      (map_pow (vertex F (overInt A) ⦋m⦌ j) x p.val).symm)

private theorem ordered_apply (A : SmoothZ) (p : Nat.Primes) (m : ℕ) (a : A.obj) (x : Fin m → A.obj) :
    (ordered A).f m (residue aug ((totalComplex habiroData A).X m) (numerator p A m a x)) =
      a ^ p.val • exteriorPower.ιMulti A.obj m
        (fun i => KaehlerDifferential.D ℤ A.obj (x i ^ p.val)) := by
  let E := overInt A
  let Z := (RelativeNerve.nerve F E).obj ⦋m⦌
  let q : (B[A]).obj ⦋m⦌ →+* ((diagonalAlgebras F).obj E).obj ⦋m⦌ :=
    (((comparison F).app E).app ⦋m⦌).hom.toRingHom.comp
      ((Ideal.Quotient.mk J(Z)).comp ((nerveIso A).hom.app ⦋m⦌).hom.toRingHom)
  have hq (j : Fin (m+1)) (b : A.obj) : q (coord A j b ^ p.val) =
      vertex F E ⦋m⦌ j (b ^ p.val) := labelValue A p m j b
  have he := ordered_edge_product («S» := ℤ) (RingHom.id E.obj) (vertex F E ⦋m⦌)
    (forms F E m).toAddMonoidHom (forms_word F E) (a ^ p.val) (fun i => x i ^ p.val)
  refine Eq.trans ?_ he
  refine Eq.trans (congrArg (onLabels F E m) (cochain_apply A m (numerator p A m a x))) ?_
  change forms F E m (q (numerator p A m a x)) = _
  rw [numerator, map_mul, map_prod]
  simp only [map_sub, hq]
  rfl

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. The ordered comparison at q = 1
sends the cleared symbol to the form with p-th power entries. -/
theorem integral (A : SmoothZ) :
    ∃ g : G[aug].obj (totalComplex habiroData A) ⟶ deRham.obj A, QuasiIso g ∧
      ∀ (p : Nat.Primes) (m : ℕ) (a : A.obj) (x : Fin m → A.obj),
        g.f m (residue aug ((totalComplex habiroData A).X m) (numerator p A m a x)) =
          a ^ p.val • exteriorPower.ιMulti A.obj m
            (fun i => KaehlerDifferential.D ℤ A.obj (x i ^ p.val)) :=
  ⟨ordered A, ordered_quasiIso A, ordered_apply A⟩

end IntegralNerve
end Masullo.ADII.Hab.PrimePower.Symbols
