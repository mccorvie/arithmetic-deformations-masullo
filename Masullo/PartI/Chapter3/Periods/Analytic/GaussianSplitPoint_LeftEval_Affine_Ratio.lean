module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval_Affine_Frame
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval_Affine_Ratio_Imports

/-! The integral ratio of a natural additive comparison on étale constants. -/
public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit.AffineFrame
open Polynomial
local notation "B₂" => Localization.Away (2 : ℤ)
local notation "G(" R ")" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "z(" R ")" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "A" => G(B₂)
local notation "i₀" => z(B₂)
local notation "A₁" => Localization.Away (2 + i₀)
private theorem quadMonic (R : Type) [CommRing R] :
    (Polynomial.X ^ 2 + 1 : Polynomial R).Monic := by
  simpa only [map_one] using monic_X_pow_add_C (1 : R) two_ne_zero

private theorem rootSq (R : Type) [CommRing R] : z(R) ^ 2 + 1 = 0 := by
  have e := AdjoinRoot.mk_self (f := (Polynomial.X ^ 2 + 1 : Polynomial R))
  rwa [map_add, map_pow, AdjoinRoot.mk_X, map_one] at e

/-- Reindex the monic power basis by the two coefficients. -/
private theorem pairBijective (R : Type) [CommRing R] [Nontrivial R] :
    Function.Bijective (fun p : R × R =>
      algebraMap R G(R) p.1 + algebraMap R G(R) p.2 * z(R)) := by
  have hd : (Polynomial.X ^ 2 + 1 : Polynomial R).natDegree = 2 := by
    simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : R)) (n := 2))
  let b := (AdjoinRoot.powerBasis' (quadMonic R)).basis.reindex (finCongr hd)
  let e := (LinearEquiv.piFinTwo R (fun _ => R)).symm.trans b.equivFun.symm
  have he : ⇑e = fun p : R × R =>
      algebraMap R G(R) p.1 + algebraMap R G(R) p.2 * z(R) := by
    funext p
    rw [LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
    simp only [b, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
      AdjoinRoot.powerBasis'_gen, Algebra.smul_def]
    change algebraMap R G(R) p.1 * z(R) ^ 0 + algebraMap R G(R) p.2 * z(R) ^ 1 = _
    rw [pow_zero, mul_one, pow_one]
  rw [← he]
  exact e.bijective

private theorem gaussianDomain : IsDomain A := by
  let b : B₂ →+* ℝ := IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom ℝ)
    (by simp)
  have hb : Function.Injective b := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (2 : ℤ)) b).mpr
    intro x y
    simp only [b, IsLocalization.Away.lift_eq, Int.coe_castRingHom, Int.cast_inj]
    exact (IsLocalization.injective B₂
      (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num : (2 : ℤ) ≠ 0))).eq_iff
  let e := AdjoinRoot.lift (Complex.ofRealHom.comp b) Complex.I (f := Polynomial.X ^ 2 + 1) (by
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, Complex.I_sq, neg_add_cancel])
  have : IsDomain B₂ := Localization.Away.isDomain (by norm_num : (2 : ℤ) ≠ 0)
  have he : Function.Injective e := by
    intro X₀ Y₀ h
    obtain ⟨⟨x,y⟩, rfl⟩ := (pairBijective B₂).surjective X₀
    obtain ⟨⟨u,v⟩, rfl⟩ := (pairBijective B₂).surjective Y₀
    simp only [e, map_add, map_mul, AdjoinRoot.algebraMap_eq (Polynomial.X ^ 2 + 1 : Polynomial B₂),
      AdjoinRoot.lift_of, AdjoinRoot.lift_root, RingHom.comp_apply, Complex.ofRealHom_eq_coe] at h
    have hx := congrArg Complex.re h
    have hy := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.I_re, mul_zero, sub_zero,
      add_zero, Complex.add_im, Complex.ofReal_im, Complex.I_im, mul_one, zero_add] at hx hy
    rw [hb hx, hb hy]
  exact he.isDomain e

private theorem gaussianSplitFive :
    (2 + i₀) ≠ 0 ∧ ¬IsUnit (algebraMap A A₁ (2 - i₀)) := by
  have : Nontrivial (ZMod 5) := ⟨0, 1, by decide⟩
  let b : B₂ →+* ZMod 5 := IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom (ZMod 5))
    (by exact isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 5), by decide⟩)
  let e := AdjoinRoot.lift b (2 : ZMod 5) (f := Polynomial.X ^ 2 + 1) (by
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
    decide)
  have hu : IsUnit (e (2 + i₀)) := by
    rw [map_add, map_ofNat, AdjoinRoot.lift_root]
    exact isUnit_iff_exists_inv.mpr ⟨(4 : ZMod 5), by decide⟩
  refine ⟨fun h => hu.ne_zero (by rw [h, map_zero]), fun h => ?_⟩
  have hv := h.map (IsLocalization.Away.lift _ hu : A₁ →+* ZMod 5)
  exact hv.ne_zero (by rw [IsLocalization.Away.lift_eq, map_sub, map_ofNat,
    AdjoinRoot.lift_root, sub_self])

private theorem additiveRoot {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (i : R) (hi : i ^ 2 + 1 = 0) (hu : IsUnit (2 + i)) (hv : ¬IsUnit (2 - i))
    (f : R →+ R) : f i = i * f 1 := by
  let g (x : R) := f (i*x) - i * f x
  have hg (x : R) : g ((2 + i) * x) = (2 - i) * g x := by
    have h : i * ((2 + i) * x) = i*x + i*x + -x := by
      rw [← mul_assoc, mul_add, ← pow_two, eq_neg_of_add_eq_zero_left hi]
      ring
    dsimp only [g]
    rw [h, add_mul, two_mul, map_add, map_add, map_neg, map_add, map_add]
    linear_combination -(f x) * hi
  have hd (n : ℕ) (x : R) : (2 - i) ^ n ∣ g x := by
    induction n generalizing x with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      obtain ⟨y, hy⟩ := (hu.dvd : 2 + i ∣ x)
      rw [hy, hg, pow_succ']
      exact mul_dvd_mul_left _ (ih y)
  have hz : g 1 ∈ (⨅ n : ℕ, Ideal.span {2 - i} ^ n : Ideal R) := by
    rw [Submodule.mem_iInf]
    intro n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hd _ _
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (mt Ideal.span_singleton_eq_top.mp hv),
    Ideal.mem_bot] at hz
  simpa only [g, mul_one, sub_eq_zero] using hz

/-- A comparison on integral degree-zero constants which commutes with the open
where 2 + i is invertible respects multiplication of the unit by i. -/
private theorem gaussianAdditiveRatio (f : A →+ PowerSeries A) (g : A₁ →+ PowerSeries A₁)
    (hnat : ∀ x, PowerSeries.map (algebraMap A A₁) (f x) = g (algebraMap A A₁ x)) :
    f i₀ = PowerSeries.C i₀ * f 1 := by
  have : IsDomain A := gaussianDomain
  obtain ⟨hu, hv⟩ := gaussianSplitFive
  have : IsDomain A₁ := Localization.Away.isDomain hu
  let b := algebraMap A A₁
  have hb : Function.Injective b := IsLocalization.injective A₁
    (powers_le_nonZeroDivisors_of_noZeroDivisors hu)
  apply PowerSeries.map_injective b hb
  rw [map_mul, PowerSeries.map_C, hnat, hnat, map_one]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_C_mul]
  have h := IsLocalization.Away.algebraMap_isUnit (S := A₁) (2 + i₀)
  rw [map_add, map_ofNat] at h
  rw [map_sub, map_ofNat] at hv
  exact additiveRoot (b i₀) (by rw [← map_pow, ← map_one b, ← map_add, rootSq, map_zero])
    h hv ((PowerSeries.coeff n).toAddMonoidHom.comp g)

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit.AffineFrame

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit.AffineFrame

open CategoryTheory Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADII.EtaleSection Masullo.Foundations.PrismaticSite
open Hab.TaylorBaseChange CoherentChange PeriodLabels AOmega
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => Affine.smoothRings.FullSubcategory
local notation "H₀(" R ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 1) 0
local notation "Res" => ModuleCat.restrictScalars taylor
local notation "res" => Functor.mapDerivedCategory (Res)
local notation "T(" A ")" => Functor.obj taylorCochains A
local notation "hh(" K ")" => Iso.app (Functor.mapDerivedCategoryHomologyIso (Res) 0) K

section Action
variable (α : taylorCochains ⋙ res ⟶ taylorCochains ⋙ res)

private def action (A : Sm) : (H₀(Sh)).obj T(A) →+ (H₀(Sh)).obj T(A) :=
  ((hh(T(A))).inv ≫ (H₀(Habiro)).map (α.app A) ≫ (hh(T(A))).hom).hom.toAddMonoidHom

private theorem action_natural {A B : Sm} (f : A ⟶ B) (x : (H₀(Sh)).obj T(A)) :
    ((H₀(Sh)).map (taylorCochains.map f)).hom (action α A x) =
      action α B (((H₀(Sh)).map (taylorCochains.map f)).hom x) := by
  let e := (Res).mapDerivedCategoryHomologyIso 0
  let a (C : Sm) := e.inv.app T(C) ≫ (H₀(Habiro)).map (α.app C) ≫ e.hom.app T(C)
  let g := taylorCochains.map f
  have h : a A ≫ (H₀(Sh) ⋙ Res).map g = (H₀(Sh) ⋙ Res).map g ≫ a B := by
    unfold a
    rw [Category.assoc, Category.assoc, ← e.hom.naturality, ← Category.assoc _ (e.inv.app _),
      e.inv.naturality, Category.assoc]
    have hn := congrArg (H₀(Habiro)).map (α.naturality f)
    rw [Functor.map_comp, Functor.map_comp] at hn
    exact congrArg (e.inv.app T(A) ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e.hom.app T(B)) hn.symm).trans (Category.assoc _ _ _)))
  exact ConcreteCategory.congr_hom h x

variable (A : Sm) {n : ℕ} (F : FramedPresentation 0 n (S ⊗[ℤ] A.obj))

private def onConstants : A.obj →+ PowerSeries A.obj :=
  (coordinates A F).toAddMonoidHom.comp ((action α A).comp
    ((coordinates A F).symm.toAddMonoidHom.comp PowerSeries.C.toAddMonoidHom))

private theorem onConstants_natural {B : Sm} {m : ℕ} (G : FramedPresentation 0 m (S ⊗[ℤ] B.obj))
    (hA : Algebra.Etale ℤ A.obj) (hB : Algebra.Etale ℤ B.obj) (f : A ⟶ B) (x : A.obj) :
    PowerSeries.map f.hom.hom (onConstants α A F x) = onConstants α B G (f.hom.hom x) := by
  let y := (coordinates A F).symm (PowerSeries.C x)
  have hy : ((H₀(Sh)).map (taylorCochains.map f)).hom y =
      (coordinates B G).symm (PowerSeries.C (f.hom.hom x)) := by
    apply (coordinates B G).injective
    rw [coordinates_natural A F G hA hB, AddEquiv.apply_symm_apply]
    rw [AddEquiv.apply_symm_apply, PowerSeries.map_C]
  change PowerSeries.map _ (coordinates A F (action α A y)) = _
  rw [← coordinates_natural A F G hA hB, action_natural, hy]
  rfl

private theorem frames (hA : Algebra.Etale ℤ A.obj) :
    ∃ n : ℕ, Nonempty (FramedPresentation 0 n (S ⊗[ℤ] A.obj)) := by
  have := constantLift_etale A hA
  obtain ⟨n,P,_⟩ := Affine.exists_framedPresentation (by infer_instance) (emptyFrame this)
  exact ⟨n,⟨P⟩⟩

private theorem unit_series (hA : Algebra.Etale ℤ A.obj) :
    ∃ a : Sh, onConstants α A F 1 = PowerSeries.map (Int.castRingHom A.obj) (periodTaylorEquiv a) := by
  let Z : Sm := ⟨CommRingCat.of ℤ, by change Algebra.Smooth ℤ ℤ; infer_instance⟩
  have hZ : Algebra.Etale ℤ Z.obj := inferInstanceAs (Algebra.Etale ℤ ℤ)
  obtain ⟨_,⟨G⟩⟩ := frames Z hZ
  let f : Z ⟶ A := ObjectProperty.homMk (CommRingCat.ofHom (Int.castRingHom A.obj))
  refine ⟨periodTaylorEquiv.symm (onConstants α Z G 1), ?_⟩
  have he := onConstants_natural α Z G F hZ hA f 1
  rw [map_one f.hom.hom] at he
  rw [RingEquiv.apply_symm_apply]
  exact he.symm

end Action

local notation "B₂" => Localization.Away (2 : ℤ)
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "A₀" => Gaussian.algebra
local notation "U" => Localization.Away (2 + gaussZ)

section Gaussian
attribute [local instance high] Ring.toIntAlgebra
variable (α : taylorCochains ⋙ res ⟶ taylorCochains ⋙ res)
  {n : ℕ} (F : FramedPresentation 0 n (S ⊗[ℤ] Gaussian.algebra.obj))

private theorem gaussian_series :
    onConstants α A₀ F gaussZ = PowerSeries.C (R := Gaussian.algebra.obj) gaussZ * onConstants α A₀ F 1 := by
  have hU : Algebra.Etale ℤ U := by
    apply RingHom.etale_algebraMap.mp
    rw [RingHom.ext_int (algebraMap ℤ U) ((algebraMap GaussA U).comp (algebraMap ℤ GaussA))]
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.etale_algebraMap.mpr gaussianAlgebra_etale)
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (2 + gaussZ)))
  let B : Sm := ⟨CommRingCat.of U, by change Algebra.Smooth ℤ U; infer_instance⟩
  obtain ⟨_,⟨G⟩⟩ := frames B hU
  let b : GaussA →+* U := algebraMap GaussA U
  let f : A₀ ⟶ B := ObjectProperty.homMk (CommRingCat.ofHom b)
  exact gaussianAdditiveRatio (onConstants α A₀ F) (onConstants α B G)
    (onConstants_natural α A₀ F G gaussianAlgebra_etale hU f)

private theorem common_scale :
    ∃ a : Sh, ∀ x : GaussA, x = 1 ∨ x = gaussZ →
      action α A₀ ((coordinates A₀ F).symm (PowerSeries.C x)) =
        a • ((H₀(Sh)).map (taylorCocycleClass A₀
          (etaleZeroCocycle A₀ gaussianAlgebra_etale gaussianUnitStage x))).hom generator := by
  obtain ⟨a,ha⟩ := unit_series α A₀ F gaussianAlgebra_etale
  refine ⟨a, fun x hx => ?_⟩
  apply (coordinates A₀ F).injective
  erw [coordinates_smul A₀ F, coordinates_constant A₀ F, ← ha]
  change onConstants α A₀ F x = _
  rcases hx with rfl | rfl
  · erw [map_one PowerSeries.C, mul_one]
    rfl
  · exact (gaussian_series α F).trans (mul_comm _ _)

end Gaussian

section Representatives

local notation "V(" K ")" => (unitSingle Habiro ⟶ Functor.obj (res) K)

/-- The class of a representative, viewed in the original Taylor cohomology group. -/
def value {K : DerivedCategory (ModuleCat.{0} Sh)} (f : V(K)) : (H₀(Sh)).obj K :=
  (hh(K)).hom.hom (((H₀(Habiro)).map f).hom (singleUnitGenerator Habiro))

private theorem bijective_value (K : DerivedCategory (ModuleCat.{0} Sh)) :
    Function.Bijective (value (K := K)) := by
  let e := DerivedCategory.homologyFromSingleAddEquiv (ModuleCat.of Habiro Habiro)
    ((res).obj K) 0
  constructor
  · intro f g h
    apply e.injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact (ModuleCat.mono_iff_injective (hh(K)).hom).mp inferInstance h
  · intro y
    obtain ⟨φ, hφ⟩ := e.surjective
      (ModuleCat.ofHom (LinearMap.toSpanSingleton Habiro _ ((hh(K)).inv.hom y)))
    refine ⟨φ, (congrArg (hh(K)).hom.hom ((ConcreteCategory.congr_hom hφ (1 : Habiro)).trans
      (one_smul Habiro _))).trans (ModuleCat.hom_inv_apply (hh(K)) _)⟩

/-- Postcomposition on Taylor representatives acts by ordinary cohomology. -/
theorem value_map {K K' : DerivedCategory (ModuleCat.{0} Sh)}
    (f : V(K)) (g : K ⟶ K') :
    value (f ≫ (res).map g) = ((H₀(Sh)).map g).hom (value f) := by
  unfold value
  rw [Functor.map_comp]
  exact ConcreteCategory.congr_hom (((Res).mapDerivedCategoryHomologyIso 0).hom.naturality g)
    (((H₀(Habiro)).map f).hom (singleUnitGenerator Habiro))

open Masullo.Complete.CrystallineSite in
/-- Transporting a Gaussian constant reads the image of its original section. -/
theorem value_gaussian {K : DerivedCategory (ModuleCat.{0} Sh)}
    (f : DerivedCategory.Plus.ι.obj (completedSiteCohomology (smoothScheme gaussian.hom gs)) ⟶
      (res).obj K) (x : GaussA) :
    value (gaussianConstantMap x ≫ f) =
      (hh(K)).hom.hom (((H₀(Habiro)).map f).hom (gaussianSections.symm (PowerSeries.C x))) := by
  unfold value
  rw [Functor.map_comp]
  exact congrArg (fun y => (hh(K)).hom.hom (((H₀(Habiro)).map f).hom y))
    (gaussianConstantMap_apply x)

private theorem value_act (α : taylorCochains ⋙ res ⟶ taylorCochains ⋙ res)
    (A : Sm) (f : V(T(A))) :
    value (f ≫ α.app A) = action α A (value f) := by
  unfold value action
  rw [Functor.map_comp]
  let x := ((H₀(Habiro)).map f).hom (singleUnitGenerator Habiro)
  let a := (H₀(Habiro)).map (α.app A)
  let e := hh(T(A))
  change e.hom.hom (a.hom x) = e.hom.hom (a.hom (e.inv.hom (e.hom.hom x)))
  rw [ModuleCat.inv_hom_apply]

/-- On the Gaussian unit and root any natural additive comparison yields a
single map into the restricted Taylor unit, before changing period rings. -/
theorem common_representative (α : taylorCochains ⋙ res ⟶ taylorCochains ⋙ res)
    {n : ℕ} (F : FramedPresentation 0 n (S ⊗[ℤ] Gaussian.algebra.obj))
    (v : GaussA → V(T(A₀)))
    (hv : ∀ x, coordinates A₀ F (value (v x)) = PowerSeries.C (x : Gaussian.algebra.obj)) :
    ∃ m : V(unitSingle Sh), ∀ x : GaussA, x = 1 ∨ x = gaussZ →
      v x ≫ α.app A₀ = m ≫ (res).map (taylorCocycleClass A₀
        (etaleZeroCocycle A₀ gaussianAlgebra_etale gaussianUnitStage x)) := by
  obtain ⟨a,ha⟩ := common_scale α F
  obtain ⟨m,hm⟩ := (bijective_value (unitSingle Sh)).surjective (a • generator)
  refine ⟨m, fun x hx => (bijective_value T(A₀)).injective ?_⟩
  have h := (coordinates A₀ F).eq_symm_apply.mpr (hv x)
  erw [value_act, value_map, hm, map_smul, h]
  exact ha x hx

end Representatives
end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit.AffineFrame
