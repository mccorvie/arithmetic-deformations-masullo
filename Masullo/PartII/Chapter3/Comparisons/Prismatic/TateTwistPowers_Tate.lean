module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineTate
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_BaseChange

/-!
# The Tate lines `A{n}`

Complete, Definition II.3.8.1.1 and Theorem II.3.8.1.2, p. 207. The module `H⁰(A{-1})`, where
`A{-1}` is the shifted cofibre of the unit `Â → C_A(ℙ¹)`, is an invertible `Â`-module. Its dual is
`A{1}`, and `A{n}` is the signed tensor power of `A{1}`. We give the canonical isomorphisms
`A{m} ⊗ A{n} ≅ A{m+n}` and `A{-n} ≅ Hom(A{n}, Â)`, and identify `A{-1}` with the original object.

A generator of `H⁰(A{-1})` exists, but it depends on choices and is not used in any isomorphism here.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory TensorProduct
open Masullo.ADIV.PrimeComparison Masullo.ADIV.ProjectiveLineTate
open Masullo.Foundations.PrismaticSite.ContinuousForms

attribute [local instance] HasDerivedCategory.standard

universe u

section Heart

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- An object which is isomorphic to an object in degree zero is canonically isomorphic to its
cohomology in degree zero: there is exactly one isomorphism which is the identity on `H⁰`. -/
theorem existsUnique_singleIso {K : DerivedCategory C}
    (h : Nonempty (K ≅ (DerivedCategory.singleFunctor C 0).obj
      ((DerivedCategory.homologyFunctor C 0).obj K))) :
    ∃! e : K ≅ (DerivedCategory.singleFunctor C 0).obj ((DerivedCategory.homologyFunctor C 0).obj K),
      (DerivedCategory.homologyFunctor C 0).map e.hom ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).hom.app _ = 𝟙 _ := by
  obtain ⟨e⟩ := h
  let M := (DerivedCategory.homologyFunctor C 0).obj K
  let t := DerivedCategory.singleFunctorCompHomologyFunctorIso C 0
  let c : M ≅ M := (DerivedCategory.homologyFunctor C 0).mapIso e ≪≫ t.app M
  have hn (g : M ⟶ M) : (DerivedCategory.homologyFunctor C 0).map
      ((DerivedCategory.singleFunctor C 0).map g) ≫ t.hom.app M = t.hom.app M ≫ g :=
    t.hom.naturality g
  refine ⟨e ≪≫ (DerivedCategory.singleFunctor C 0).mapIso c.symm, ?_, fun e' he' => ?_⟩
  · change (DerivedCategory.homologyFunctor C 0).map (e.hom ≫ _) ≫ _ = _
    rw [Functor.map_comp, Category.assoc]
    exact (congrArg (_ ≫ ·) (hn c.inv)).trans ((Category.assoc _ _ _).symm.trans c.hom_inv_id)
  · obtain ⟨g, hg⟩ := (DerivedCategory.singleFunctor C 0).map_surjective (e.inv ≫ e'.hom)
    have hg' : e'.hom = e.hom ≫ (DerivedCategory.singleFunctor C 0).map g := by
      rw [hg, Iso.hom_inv_id_assoc]
    have h₁ : c.hom ≫ g = 𝟙 _ := by
      dsimp only at he'
      rw [hg', Functor.map_comp, Category.assoc] at he'
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hn g).symm).trans he')
    have h₂ : g = c.inv := ((Iso.eq_inv_comp c).mpr h₁).trans (Category.comp_id _)
    exact Iso.ext (hg'.trans (congrArg (fun q => e.hom ≫ (DerivedCategory.singleFunctor C 0).map q) h₂))

end Heart

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}

local notation "Â" => AdicCompletion G.I A

variable (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete, Definition II.3.8.1.1, p. 207. The `Â`-module underlying
`A{-1} = cofib(Â → C_A(ℙ¹))[2]`. -/
@[expose] def inverseTateLine : ModuleCat.{u} Â :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 0).obj (inverseTate N k)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The module `A{-1}` is invertible. -/
theorem inverseTateLine_invertible (hc : G.IsICrystalline) :
    Module.Invertible Â (inverseTateLine N k) :=
  (inverseTate_invertible N k hc).1

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The object `A{-1}` is its module in degree zero. This
isomorphism is the identity on cohomology. -/
def inverseTateIso (hc : G.IsICrystalline) : inverseTate N k ≅
    (DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj (inverseTateLine N k) :=
  (existsUnique_singleIso (inverseTate_invertible N k hc).2).choose

theorem inverseTateIso_homology (hc : G.IsICrystalline) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 0).map (inverseTateIso N k hc).hom ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} Â) 0).hom.app _ = 𝟙 _ :=
  (existsUnique_singleIso (inverseTate_invertible N k hc).2).choose_spec.1

/-- Paper: Complete, Definition II.3.8.1.1, p. 207. The Tate line `A{1}`, the dual of `A{-1}`. -/
@[expose] def tateLineOne : ModuleCat.{u} Â := dualLine (inverseTateLine N k)

theorem tateLineOne_invertible (hc : G.IsICrystalline) : Module.Invertible Â (tateLineOne N k) :=
  have := inverseTateLine_invertible N k hc
  dualLine_invertible _

/-- Paper: Complete, Definition II.3.8.1.1, p. 207. The Tate lines `A{n}` for all integers `n`. -/
@[expose] def tatePower (n : ℤ) : ModuleCat.{u} Â := linePower (tateLineOne N k) n

variable {N k}

theorem tatePower_invertible (hc : G.IsICrystalline) (n : ℤ) :
    Module.Invertible Â (tatePower N k n) :=
  have := tateLineOne_invertible N k hc
  linePower_invertible _ n

/-- In weight zero the Tate line is the base ring. -/
@[expose] def tatePowerZero : tatePower N k 0 ≃ₗ[Â] Â := linePowerZero (tateLineOne N k)

/-- Equal weights give the same Tate line. -/
@[expose] def tatePowerCast {m n : ℤ} (h : m = n) : tatePower N k m ≃ₗ[Â] tatePower N k n :=
  linePowerCast (tateLineOne N k) h

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. In weight one the Tate line is the dual of
`A{-1}`. -/
def tatePowerOne (hc : G.IsICrystalline) :
    tatePower N k 1 ≃ₗ[Â] Module.Dual Â (inverseTateLine N k) :=
  have := tateLineOne_invertible N k hc
  linePowerOne (tateLineOne N k)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. In weight `-1` the tensor power recovers the module
of the shifted cofibre. -/
@[expose] def tatePowerNegOne (hc : G.IsICrystalline) : tatePower N k (-1) ≃ₗ[Â] inverseTateLine N k :=
  have := inverseTateLine_invertible N k hc
  dualPowerNegOne (inverseTateLine N k)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The shifted cofibre of the unit is the Tate line of
weight `-1` in degree zero. -/
def inverseTatePowerIso (hc : G.IsICrystalline) : inverseTate N k ≅
    (DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj (tatePower N k (-1)) :=
  inverseTateIso N k hc ≪≫ (DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).mapIso
    (tatePowerNegOne hc).symm.toModuleIso

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The canonical product
`A{m} ⊗ A{n} ≅ A{m+n}`. -/
@[expose] def tateMul (hc : G.IsICrystalline) (m n : ℤ) :
    tatePower N k m ⊗[Â] tatePower N k n ≃ₗ[Â] tatePower N k (m + n) :=
  have := tateLineOne_invertible N k hc
  lineMul (tateLineOne N k) m n

theorem tateMul_zero (hc : G.IsICrystalline) {m : ℤ} (x : tatePower N k m) (r : Â) :
    tateMul hc m 0 (x ⊗ₜ tatePowerZero.symm r) = tatePowerCast (add_zero m).symm (r • x) :=
  have := tateLineOne_invertible N k hc
  lineMul_zero x r

theorem tateMul_zero_left (hc : G.IsICrystalline) (n : ℤ) (r : Â) (y : tatePower N k n) :
    tateMul hc 0 n (tatePowerZero.symm r ⊗ₜ y) = tatePowerCast (zero_add n).symm (r • y) :=
  have := tateLineOne_invertible N k hc
  lineMul_zero_left n r y

theorem tateMul_assoc (hc : G.IsICrystalline) {a b : ℤ} (c : ℤ) (x : tatePower N k a)
    (y : tatePower N k b) (z : tatePower N k c) :
    tatePowerCast (add_assoc a b c) (tateMul hc (a + b) c (tateMul hc a b (x ⊗ₜ y) ⊗ₜ z)) =
      tateMul hc a (b + c) (x ⊗ₜ tateMul hc b c (y ⊗ₜ z)) :=
  have := tateLineOne_invertible N k hc
  lineMul_assoc c x y z

theorem tateMul_comm (hc : G.IsICrystalline) {m : ℤ} (n : ℤ) (x : tatePower N k m)
    (y : tatePower N k n) :
    tateMul hc m n (x ⊗ₜ y) = tatePowerCast (add_comm n m) (tateMul hc n m (y ⊗ₜ x)) :=
  have := tateLineOne_invertible N k hc
  lineMul_comm n x y

/-- The product of opposite Tate lines, with values in the base ring. -/
def tatePairing (hc : G.IsICrystalline) (n : ℤ) :
    tatePower N k (-n) ⊗[Â] tatePower N k n ≃ₗ[Â] Â :=
  have := tateLineOne_invertible N k hc
  linePairing (tateLineOne N k) n

theorem tatePairing_apply (hc : G.IsICrystalline) (n : ℤ) (x : tatePower N k (-n))
    (y : tatePower N k n) : tatePairing hc n (x ⊗ₜ y) =
      tatePowerZero (tatePowerCast (neg_add_cancel n) (tateMul hc (-n) n (x ⊗ₜ y))) :=
  have := tateLineOne_invertible N k hc
  linePairing_apply _ n x y

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The canonical duality `A{-n} ≅ Hom(A{n}, Â)`. -/
def tateDual (hc : G.IsICrystalline) (n : ℤ) :
    tatePower N k (-n) ≃ₗ[Â] Module.Dual Â (tatePower N k n) :=
  have := tateLineOne_invertible N k hc
  lineDual (tateLineOne N k) n

theorem tateDual_apply (hc : G.IsICrystalline) (n : ℤ) (x : tatePower N k (-n))
    (y : tatePower N k n) : tateDual hc n x y = tatePairing hc n (x ⊗ₜ y) :=
  have := tateLineOne_invertible N k hc
  lineDual_apply _ n x y

end Masullo.ADIV.TateTwist
