module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Lines

/-!
# Tensoring with the signed powers of a line

Complete, §II.3.8.1, p. 206. For an invertible module `L` the functor `M ↦ M ⊗ L` is an
`R`-linear equivalence. We record its compatibility with isomorphisms and products of lines, and
deduce canonical isomorphisms `(M ⊗ Lᵐ) ⊗ Lⁿ ≅ M ⊗ Lᵐ⁺ⁿ`, `M ⊗ L⁰ ≅ M` and
`(M ⊗ Lⁿ) ⊗ L⁻ⁿ ≅ M`. None of them uses a generator of `L`.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory TensorProduct
open Masullo.ADIV.PrimeComparison Masullo.Foundations.PrismaticSite.ContinuousForms

universe u

variable {R : Type u} [CommRing R]

/-- Paper: Complete, §II.3.8.1, p. 206. The functor `M ↦ M ⊗ L`. -/
@[expose] def twistBy (L : ModuleCat.{u} R) : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (M ⊗[R] L)
  map f := ModuleCat.ofHom (f.hom.rTensor L)
  map_id M := ModuleCat.hom_ext (LinearMap.rTensor_id L M)
  map_comp f g := ModuleCat.hom_ext (LinearMap.rTensor_comp L g.hom f.hom)

theorem twistBy_map_tmul (L : ModuleCat.{u} R) {M M' : ModuleCat.{u} R} (f : M ⟶ M') (m : M)
    (l : L) : (twistBy L).map f (m ⊗ₜ[R] l) = f m ⊗ₜ[R] l := by rfl

instance twistBy_additive (L : ModuleCat.{u} R) : (twistBy L).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.rTensor_add L f.hom g.hom)

instance twistBy_linear (L : ModuleCat.{u} R) : (twistBy L).Linear R where
  map_smul f r := ModuleCat.hom_ext (LinearMap.rTensor_smul L r f.hom)

/-- Isomorphic modules give isomorphic tensor functors. -/
def twistByCongr {L L' : ModuleCat.{u} R} (e : L ≃ₗ[R] L') : twistBy L ≅ twistBy L' :=
  NatIso.ofComponents (fun M => (TensorProduct.congr (.refl R M) e).toModuleIso)
    (fun {_ _} _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

theorem twistByCongr_tmul {L L' : ModuleCat.{u} R} (e : L ≃ₗ[R] L') (M : ModuleCat.{u} R) (m : M)
    (l : L) : (twistByCongr e).hom.app M (m ⊗ₜ[R] l) = m ⊗ₜ[R] e l := by rfl

/-- Tensoring twice is tensoring with a product. -/
def twistByComp {L K N : ModuleCat.{u} R} (e : L ⊗[R] K ≃ₗ[R] N) :
    twistBy L ⋙ twistBy K ≅ twistBy N :=
  NatIso.ofComponents
    (fun M => ((TensorProduct.assoc R M L K).trans
      (TensorProduct.congr (.refl R M) e)).toModuleIso)
    (fun {_ _} _ => ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))

theorem twistByComp_tmul {L K N : ModuleCat.{u} R} (e : L ⊗[R] K ≃ₗ[R] N) (M : ModuleCat.{u} R)
    (m : M) (l : L) (k : K) :
    (twistByComp e).hom.app M ((m ⊗ₜ[R] l) ⊗ₜ[R] k) = m ⊗ₜ[R] e (l ⊗ₜ[R] k) := by rfl

/-- Tensoring with a module identified with `R` is the identity. -/
def twistByUnit {L : ModuleCat.{u} R} (e : L ≃ₗ[R] R) : twistBy L ≅ 𝟭 (ModuleCat.{u} R) :=
  NatIso.ofComponents
    (fun M => ((TensorProduct.congr (.refl R M) e).trans (TensorProduct.rid R M)).toModuleIso)
    (fun {_ _} _ => ModuleCat.hom_ext (TensorProduct.ext' fun m l => (map_smul (ModuleCat.Hom.hom _) (e l) m).symm))

theorem twistByUnit_tmul {L : ModuleCat.{u} R} (e : L ≃ₗ[R] R) (M : ModuleCat.{u} R) (m : M)
    (l : L) : (twistByUnit e).hom.app M (m ⊗ₜ[R] l) = e l • m := by rfl

/-- Two lines with a perfect pairing give quasi-inverse tensor functors. -/
def twistByEquivalence {L K : ModuleCat.{u} R} (e : L ⊗[R] K ≃ₗ[R] R) :
    ModuleCat.{u} R ≌ ModuleCat.{u} R :=
  CategoryTheory.Equivalence.mk (twistBy L) (twistBy K)
    (twistByComp (N := ModuleCat.of R R) e ≪≫ twistByUnit (L := ModuleCat.of R R) (.refl R R)).symm
    (twistByComp (N := ModuleCat.of R R) ((TensorProduct.comm R K L).trans e) ≪≫
      twistByUnit (L := ModuleCat.of R R) (.refl R R))

/-- Tensoring with a line is an equivalence. -/
instance twistBy_isEquivalence (L : ModuleCat.{u} R) [Module.Invertible R L] :
    (twistBy L).IsEquivalence :=
  (twistByEquivalence (K := ModuleCat.of R (Module.Dual R L))
    ((TensorProduct.comm R L _).trans (Module.Invertible.linearEquiv R L))).isEquivalence_functor

section Powers

variable (L : ModuleCat.{u} R) [Module.Invertible R L]

/-- Paper: Complete, §II.3.8.1, p. 206. The twist `M ↦ M ⊗ Lⁿ` by a signed power of a line. -/
@[expose] def twistPower (n : ℤ) : ModuleCat.{u} R ⥤ ModuleCat.{u} R := twistBy (linePower L n)

instance twistPower_additive (n : ℤ) : (twistPower L n).Additive := twistBy_additive _

instance twistPower_linear (n : ℤ) : (twistPower L n).Linear R := twistBy_linear _

instance twistPower_isEquivalence (n : ℤ) : (twistPower L n).IsEquivalence :=
  have := linePower_invertible L n
  twistBy_isEquivalence _

/-- The twist in weight zero is the identity. -/
def twistPowerZero : twistPower L 0 ≅ 𝟭 (ModuleCat.{u} R) := twistByUnit (linePowerZero L)

/-- Equal weights give the same twist. -/
def twistPowerCast {m n : ℤ} (h : m = n) : twistPower L m ≅ twistPower L n :=
  twistByCongr (linePowerCast L h)

/-- Paper: Complete, §II.3.8.1, p. 206. The twists by `Lᵐ` and `Lⁿ` compose to the twist by
`Lᵐ⁺ⁿ`. -/
def twistPowerMul (m n : ℤ) : twistPower L m ⋙ twistPower L n ≅ twistPower L (m + n) :=
  twistByComp (lineMul L m n)

theorem twistPowerMul_tmul (m n : ℤ) (M : ModuleCat.{u} R) (x : M) (y : linePower L m)
    (z : linePower L n) : (twistPowerMul L m n).hom.app M ((x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      x ⊗ₜ[R] lineMul L m n (y ⊗ₜ[R] z) := by rfl

/-- Paper: Complete, §II.3.8.1, p. 206. The twists by opposite powers cancel, by the canonical
pairing. -/
def twistPowerCancel (n : ℤ) : twistPower L (-n) ⋙ twistPower L n ≅ 𝟭 (ModuleCat.{u} R) :=
  twistPowerMul L (-n) n ≪≫ twistPowerCast L (neg_add_cancel n) ≪≫ twistPowerZero L

theorem twistPowerCancel_tmul (n : ℤ) (M : ModuleCat.{u} R) (x : M) (y : linePower L (-n))
    (z : linePower L n) : (twistPowerCancel L n).hom.app M ((x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      linePairing L n (y ⊗ₜ[R] z) • x := by
  rw [linePairing_apply]
  rfl

/-- Isomorphic lines have isomorphic twists. -/
def twistPowerMap {L L' : ModuleCat.{u} R} [Module.Invertible R L] [Module.Invertible R L']
    (e : L ≃ₗ[R] L') (n : ℤ) : twistPower L n ≅ twistPower L' n :=
  twistByCongr (lineMap e n)

end Powers

end Masullo.ADIV.TateTwist
