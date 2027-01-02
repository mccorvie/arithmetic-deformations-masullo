module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms
public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Mathlib.RingTheory.PicardGroup
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# The conormal twist of continuous forms

Complete, Theorem II.3.8.3.1, pp. 211–212 (TeX 17346–17385), left side of (2:eq:p-ht-forms).

For the prism `(B, J)` with residue ring `C = B/J` the conormal line is the `C`-module `J/J²`. It is
not identified with `C`, and no generator of `J` is chosen. The sheaf `twistedOmega Y j n` is
`Ω̂^j ⊗ (J/J²)^(n-j)`; in weight zero it is `Ω̂^j{-j}`, with the sign of `twistedForms`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.ADIV.PrimeComparison
open scoped TensorProduct

universe u

section Lines

variable {R : Type u} [CommRing R]

private theorem tensorPower_invertible (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] (k : ℕ) : Module.Invertible R (TensorPower R k M) := by
  induction k with
  | zero => exact .congr (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | succ k ih =>
    exact .congr ((TensorProduct.congr (LinearEquiv.refl R (TensorPower R k M))
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ => M) (0 : Fin 1)).symm)
      ≪≫ₗ TensorPower.mulEquiv)

/-- All integral powers of an invertible module are invertible. -/
theorem linePower_invertible (M : ModuleCat.{u} R) [Module.Invertible R M] (n : ℤ) :
    Module.Invertible R (linePower M n) := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact (inferInstance : Module.Invertible R R)
    | succ k => exact tensorPower_invertible M (k + 1)
  | negSucc k => exact tensorPower_invertible (Module.Dual R M) (k + 1)

/-- Equal exponents give the same power. -/
def linePowerCast (M : ModuleCat.{u} R) {m n : ℤ} (h : m = n) :
    linePower M m ≃ₗ[R] linePower M n := (eqToIso (congrArg (linePower M) h)).toLinearEquiv

theorem linePowerCast_refl (M : ModuleCat.{u} R) (n : ℤ) :
    linePowerCast M (rfl : n = n) = LinearEquiv.refl R _ := by rfl

/-- The zeroth power of a line is the ring itself. -/
@[expose] def linePowerZero (M : ModuleCat.{u} R) : linePower M 0 ≃ₗ[R] R := LinearEquiv.refl R R

/-- Tensor product with a module, on modules in the universe of sheaves on the formal étale
site. -/
@[expose] def tensorFunctor (L : ModuleCat.{u} R) : ModuleCat.{u + 1} R ⥤ ModuleCat.{u + 1} R where
  obj M := ModuleCat.of R (M ⊗[R] L)
  map f := ModuleCat.ofHom (f.hom.rTensor L)
  map_id M := by
    apply ModuleCat.hom_ext
    exact LinearMap.rTensor_id L M
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.rTensor_comp L g.hom f.hom

private def cancelLine (L K : ModuleCat.{u} R) (e : L ⊗[R] K ≃ₗ[R] R) :
    tensorFunctor L ⋙ tensorFunctor K ≅ 𝟭 (ModuleCat.{u + 1} R) :=
  NatIso.ofComponents
    (fun M => ((TensorProduct.assoc R M L K).trans
      ((TensorProduct.congr (LinearEquiv.refl R M) e).trans (TensorProduct.rid R M))).toModuleIso)
    (fun {M M'} f => by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext_threefold
      intro m l k
      change e (l ⊗ₜ k) • f.hom m = f.hom (e (l ⊗ₜ k) • m)
      rw [map_smul])

/-- Tensoring with an invertible module is an equivalence. -/
theorem tensorFunctor_isEquivalence (L : ModuleCat.{u} R) [Module.Invertible R L] :
    (tensorFunctor L).IsEquivalence := by
  let K := ModuleCat.of R (Module.Dual R L)
  exact (CategoryTheory.Equivalence.mk (tensorFunctor L) (tensorFunctor K)
    (cancelLine L K ((TensorProduct.comm R L K).trans (Module.Invertible.linearEquiv R L))).symm
    (cancelLine K L (Module.Invertible.linearEquiv R L))).isEquivalence_functor

end Lines

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal

section Tensor

/-- The tensor product of a sheaf on the formal étale site with an invertible module over the
residue ring. It is formed on sections; no sheafification is needed. -/
@[expose] def tensorLine (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C)) (L : ModuleCat.{u} C)
    [Module.Invertible C L] : Sheaf (JEt Y) (ModuleCat.{u + 1} C) :=
  ⟨F.obj ⋙ tensorFunctor L, by
    have := tensorFunctor_isEquivalence L
    exact Presheaf.isSheaf_comp_of_isSheaf (JEt Y) F.obj (tensorFunctor L) F.property⟩

theorem tensorLine_obj (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C)) (L : ModuleCat.{u} C)
    [Module.Invertible C L] (V : FormalEt Y) :
    (tensorLine F L).obj.obj (op V) = ModuleCat.of C (F.obj.obj (op V) ⊗[C] L) := by rfl

theorem tensorLine_map (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C)) (L : ModuleCat.{u} C)
    [Module.Invertible C L] {V W : FormalEt Y} (f : V ⟶ W) (s : F.obj.obj (op W)) (l : L) :
    (tensorLine F L).obj.map f.op (s ⊗ₜ[C] l) = F.obj.map f.op s ⊗ₜ[C] l := by rfl

/-- Tensoring with a line is functorial in the sheaf. -/
@[expose] def tensorLineMap {F F' : Sheaf (JEt Y) (ModuleCat.{u + 1} C)} (a : F ⟶ F')
    (L : ModuleCat.{u} C) [Module.Invertible C L] : tensorLine F L ⟶ tensorLine F' L :=
  ⟨Functor.whiskerRight a.hom (tensorFunctor L)⟩

/-- Tensoring with a line is functorial for isomorphisms of lines. -/
def tensorLineCongr (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C)) {L L' : ModuleCat.{u} C}
    [Module.Invertible C L] [Module.Invertible C L'] (e : L ≃ₗ[C] L') :
    tensorLine F L ≅ tensorLine F L' :=
  (fullyFaithfulSheafToPresheaf (JEt Y) (ModuleCat.{u + 1} C)).preimageIso
    (NatIso.ofComponents (fun V =>
      (TensorProduct.congr (LinearEquiv.refl C (F.obj.obj V)) e).toModuleIso) (fun {V W} f => by
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro s l
        rfl))

theorem tensorLineCongr_apply (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C)) {L L' : ModuleCat.{u} C}
    [Module.Invertible C L] [Module.Invertible C L'] (e : L ≃ₗ[C] L') (V : FormalEt Y)
    (s : F.obj.obj (op V)) (l : L) :
    (tensorLineCongr F e).hom.hom.app (op V) (s ⊗ₜ[C] l) = s ⊗ₜ[C] e l := by rfl

end Tensor

section Conormal

variable (P) in
/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The conormal line `J/J²` of the prism, as a
module over the residue ring. -/
@[expose] def conormal : ModuleCat.{u} C := ModuleCat.of C (Ideal.Cotangent P.obj.prism.ideal)

/-- The conormal module of a bounded prism is invertible, since its ideal is. -/
instance conormal_invertible : Module.Invertible C (conormal P) := by
  have := P.obj.prism.invertible
  let e : C ⊗[P.obj.carrier] P.obj.prism.ideal ≃ₗ[P.obj.carrier]
      Ideal.Cotangent P.obj.prism.ideal :=
    TensorProduct.quotTensorEquivQuotSMul P.obj.prism.ideal P.obj.prism.ideal
  have h : Module.Invertible C (Ideal.Cotangent P.obj.prism.ideal) :=
    .congr (e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective)
  exact h

instance conormalPower_invertible (n : ℤ) : Module.Invertible C (linePower (conormal P) n) :=
  linePower_invertible (conormal P) n

variable (Y) (j : ℕ)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212, the terms of (2:eq:p-ht-forms). The sheaf
`Ω̂^j ⊗ (J/J²)^(n-j)` of continuous forms with the conormal twist. -/
@[expose] def twistedOmega (n : ℤ) : Sheaf (JEt Y) (ModuleCat.{u + 1} C) :=
  tensorLine (omegaHat Y j) (linePower (conormal P) (n - j))

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212, left side of (2:eq:p-ht-forms). In weight zero
the twist is by the power `-j` of the conormal line. -/
def twistedOmegaZero :
    twistedOmega Y j 0 ≅ tensorLine (omegaHat Y j) (linePower (conormal P) (-(j : ℤ))) :=
  tensorLineCongr (omegaHat Y j) (linePowerCast (conormal P) (zero_sub (j : ℤ)))

theorem twistedOmegaZero_apply (V : FormalEt Y) (s : (omegaHat Y j).obj.obj (op V))
    (l : linePower (conormal P) (0 - (j : ℤ))) :
    (twistedOmegaZero Y j).hom.hom.app (op V) (s ⊗ₜ[C] l) =
      s ⊗ₜ[C] linePowerCast (conormal P) (zero_sub (j : ℤ)) l := by rfl

/-- In weight `j` there is no twist. -/
def twistedOmegaSelf : twistedOmega Y j j ≅ omegaHat Y j :=
  tensorLineCongr (omegaHat Y j) (linePowerCast (conormal P) (sub_self (j : ℤ))) ≪≫
    (fullyFaithfulSheafToPresheaf (JEt Y) (ModuleCat.{u + 1} C)).preimageIso
      (NatIso.ofComponents (fun V =>
        (TensorProduct.rid C ((omegaHat Y j).obj.obj V)).toModuleIso) (fun {V W} f => by
          apply ModuleCat.hom_ext
          apply TensorProduct.ext'
          intro s c
          let c' : C := c
          exact (map_smul ((omegaHat Y j).obj.map f).hom c' s).symm))

theorem twistedOmegaSelf_apply (V : FormalEt Y) (s : (omegaHat Y j).obj.obj (op V))
    (l : linePower (conormal P) ((j : ℤ) - j)) :
    (twistedOmegaSelf Y j).hom.hom.app (op V) (s ⊗ₜ[C] l) =
      linePowerZero (conormal P) (linePowerCast (conormal P) (sub_self (j : ℤ)) l) • s := by rfl

end Conormal

end Masullo.Foundations.PrismaticSite.ContinuousForms
