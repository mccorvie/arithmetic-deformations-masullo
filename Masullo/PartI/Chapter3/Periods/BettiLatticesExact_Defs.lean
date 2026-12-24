module

public import Masullo.PartI.Chapter3.QDeRham.CompletedCrisComparison
public import Masullo.AppendixA.SingularComparison.EllipticCurve
public import Masullo.AppendixA.SingularComparison.FreeDeRhamCriterion
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.RingTheory.HahnSeries.Map
import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Defs_Imports

/-!
# Base definitions and finiteness for Betti lattices and q-crystalline cohomology

Paper: Complete Theorem I.3.5.3.2 and Proposition I.3.5.3.3, pp. 102–105.

Verbatim extraction of `habiroToD`, `smoothScheme`, `cohomologyHabiro`,
`cohomologyD`, `finite_cohomologyD`, `QY`, `toQY`, and `VY` from
`BettiLatticesExact` to keep the analytic comparison pipeline acyclic with the
closing theorem proofs.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

local notation "B(" N ")" => Localization.Away (N : ℤ)
local notation "D(" N ")" => PowerSeries (Localization.Away (N : ℤ))
local notation "L(" N ")" => LaurentSeries (Localization.Away (N : ℤ))

/-! ### The cohomology `Hⁱ(C)` of the completed structure sheaf -/

section Cohomology

open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite
open Masullo.ADI.Scholze (shToBettiD shToBettiD_spec bettiCoh)

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete §I.3.5.3, p. 102. The coefficient map `ℋ → Ŝ = ℤ⟦h⟧ → D = B⟦h⟧`, `B = ℤ[1/N]`:
Taylor expansion at `q = 1`, followed by the inclusion of coefficients `ℤ → B`. -/
@[expose] def habiroToD (N : ℕ+) : Habiro →+* D(N) := (shToBettiD N).comp taylor

/-- The map `ℋ → D` sends `q` to `1 + h`. -/
theorem habiroToD_q (N : ℕ+) :
    habiroToD N (algebraMap (Polynomial ℤ) Habiro Polynomial.X) = 1 + PowerSeries.X := by
  rw [habiroToD, RingHom.comp_apply, taylor_algebraMap]
  exact (shToBettiD_spec N).1

variable {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g)

include hg in
/-- A smooth scheme over `B = ℤ[1/N]` is smooth over `ℤ`. -/
theorem smoothSchemes_of_smooth : Descent.smoothSchemes Y := by
  have h : specZIsTerminal.from Y = g ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ B(N))) :=
    specZIsTerminal.hom_ext _ _
  have _ : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℤ B(N)))) := inferInstance
  change Smooth (specZIsTerminal.from Y)
  rw [h]
  exact MorphismProperty.comp_mem _ _ _ hg inferInstance

/-- Paper: Complete §I.3.5.3, p. 102. The scheme `Y`, smooth over `B`, as an object of the category of
smooth `ℤ`-schemes over which the `q`-crystalline sites are defined. -/
@[expose] def smoothScheme : Descent.smoothSchemes.FullSubcategory :=
  ⟨Y, smoothSchemes_of_smooth g hg⟩

variable (i : ℤ)

/-- Paper: Complete §I.3.5.3, equation (I.3.5.3.3), p. 102. The `ℋ`-module `Hⁱ(C)`, where
`C = RΓ(Cris_q(Y), Ô_{q,Y})` is the cohomology of the completed structure sheaf on the
`q`-crystalline site of `Y`. -/
@[expose] def cohomologyHabiro : ModuleCat.{0} Habiro :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i).obj
    (completedSiteCohomology (smoothScheme g hg))

section Invertibility
open Limits Masullo.Foundations Masullo.Complete.Crystals Masullo.ADII.Site.ChartLabels
open Preadditive
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

private theorem ble337_map {C E : Type*} [Category* C] [Category* E] [Preadditive C]
    [Preadditive E] (F : C ⥤ E) [F.Additive] {n : ℕ} {A : C} (ha : IsIso (n • 𝟙 A)) :
    IsIso (n • 𝟙 (F.obj A)) := by
  rw [← F.map_id, ← F.map_nsmul]
  infer_instance

private theorem ble337_iso {C : Type*} [Category* C] [Preadditive C] {n : ℕ}
    {A Z : C} (e : A ≅ Z) (ha : IsIso (n • 𝟙 A)) : IsIso (n • 𝟙 Z) := by
  have he : n • 𝟙 Z = e.inv ≫ (n • 𝟙 A) ≫ e.hom := by
    rw [nsmul_comp, Category.id_comp, comp_nsmul, e.inv_hom_id]
  rw [he]
  infer_instance

private theorem ble337_coker (R : Type) [CommRing R] [Algebra Habiro R]
    (n : ℕ) (r : Habiro) (hc : IsCoprime (n : R) (algebraMap Habiro R r)) :
    IsIso (n • 𝟙 (cokernel (r • 𝟙 (ModuleCat.of Habiro R)))) := by
  obtain ⟨a, b, hab⟩ := hc
  let A := ModuleCat.of Habiro R
  let m (x : R) : A ⟶ A := ModuleCat.ofHom (LinearMap.mulLeft R x |>.restrictScalars Habiro)
  let f := r • 𝟙 A
  have comm (x : R) : f ≫ m x = m x ≫ f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    change x * (r • (y : R)) = r • (x * (y : R))
    rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
  let p := cokernel.π f
  let k := cokernel.desc f (m a ≫ p) (by
    rw [← Category.assoc, comm, Category.assoc, cokernel.condition, comp_zero])
  have he : n • m a + m b ≫ f = 𝟙 A := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    change n • (a * (y : R)) + r • (b * (y : R)) = (y : R)
    rw [nsmul_eq_mul, Algebra.smul_def, ← mul_assoc, ← mul_assoc, mul_comm _ a,
      mul_comm _ b, ← add_mul, hab, one_mul]
  have hk : n • k = 𝟙 (cokernel f) := by
    apply (cancel_epi p).mp
    rw [comp_nsmul, cokernel.π_desc, ← nsmul_comp, Category.comp_id]
    have h1 := congrArg (· ≫ p) he
    rw [add_comp, Category.assoc, cokernel.condition, comp_zero, add_zero, Category.id_comp] at h1
    exact h1
  exact ⟨k, by rw [nsmul_comp, Category.id_comp]; exact hk,
    by rw [comp_nsmul, Category.comp_id]; exact hk⟩

/-- Lift the inverse of `N` on the affine étale chart. A power of the error
`1 - N b` belongs to `(h)` by the augmentation kernel bound. -/
private theorem ble337_chart {X : Descent.smoothSchemes.FullSubcategory}
    (u : X.obj ⟶ Spec (CommRingCat.of B(N))) (W : CrisQ X) (s : ℕ) :
    IsCoprime (N.val : (structureAlgebras X).obj (Opposite.op W))
      (algebraMap Habiro _ (H ^ s)) := by
  let j := W.idx
  have hu : IsUnit (N.val : B(N)) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := B(N)) (N : ℤ)
  have hv := hu.map (Spec.preimage (toX j ≫ u)).hom
  rw [map_natCast] at hv
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hv
  obtain ⟨b, rfl⟩ := j.augmentation_surjective v
  have hd := augmentation_ker_pow j (1 - N.val * b) (by
    rw [map_sub, map_mul, map_one, map_natCast, sub_eq_zero]; exact hv.symm)
  have hc : IsCoprime (N.val : j.ring) (1 - N.val * b) :=
    ⟨b, 1, by rw [one_mul, mul_comm b, add_sub_cancel]⟩
  have ht : IsCoprime (N.val : j.ring) (j.scalarS h) :=
    hc.pow_right.of_isCoprime_of_dvd_right (Ideal.mem_span_singleton.mp hd)
  let φ : j.ring →+* (structureAlgebras X).obj (Opposite.op W) := (Spec.preimage W.W.hom).hom
  have hw := ht.map φ
  rw [map_natCast] at hw
  rw [map_pow, structureAlgebras_algebraMap]
  rw [← j.scalar_ofS h] at hw
  exact hw.pow_right

/-- Sheafification preserves the presheaf cokernel on which Bézout gives an inverse. -/
private theorem ble337_quotient {X : Descent.smoothSchemes.FullSubcategory}
    (u : X.obj ⟶ Spec (CommRingCat.of B(N))) (s : ℕ) :
    IsIso (N.val • 𝟙 (quotientSheaf X s)) := by
  let F := presheafToSheaf (topology X) (ModuleCat.{0} Habiro)
  let f := hPowMul X s (structureSheaf X)
  let e := asIso ((sheafificationAdjunction (topology X) (ModuleCat.{0} Habiro)).counit.app
    (structureSheaf X))
  refine ble337_iso ((PreservesCokernel.iso F f.hom) ≪≫
    cokernel.mapIso _ f e e ((sheafificationAdjunction _ _).counit.naturality f)) ?_
  apply ble337_map F
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro W
  let E := (evaluation (CrisQ X)ᵒᵖ (ModuleCat.{0} Habiro)).obj W
  let a := (structureSheafIso X).app W
  rw [NatTrans.app_nsmul, NatTrans.id_app]
  refine ble337_iso ((cokernel.mapIso _ (E.map f.hom) a a ?_) ≪≫
    (PreservesCokernel.iso E f.hom).symm)
    (ble337_coker ((structureAlgebras X).obj W) N.val (H ^ s) (ble337_chart u W.unop s))
  exact ModuleCat.hom_ext (LinearMap.ext fun y => map_smul a.hom.hom (H ^ s) y)

private theorem ble337_lim (J C : Type*) [Category* J] [Category* C] [Preadditive C]
    [HasLimitsOfShape J C] : (lim : (J ⥤ C) ⥤ C).Additive where
  map_add {F G s t} := by
    refine limit.hom_ext fun j => ?_
    simp only [lim_map, limMap_π, add_comp, comp_add, NatTrans.app_add]

/-- Pass invertibility through the limit defining the completed sheaf,
then through derived global sections and cohomology by additivity. -/
private theorem ble337_invert :
    Function.Bijective (fun x : cohomologyHabiro g hg i => N.val • x) := by
  let X := smoothScheme g hg
  have hT : IsIso (N.val • 𝟙 (quotientTower X)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun s => by
      rw [NatTrans.app_nsmul, NatTrans.id_app]
      exact ble337_quotient (X := X) g s.unop
  have := ble337_lim ℕᵒᵖ (Sheaf (topology X) (ModuleCat.{0} Habiro))
  have hm : IsIso (N.val • 𝟙 (completedSheaf X)) := ble337_map lim hT
  have h0 := ble337_map (DerivedCategory.Plus.singleFunctor
    (Sheaf (topology X) (ModuleCat.{0} Habiro)) 0) hm
  have hΓ := ble337_map (ChartSite.globalSections Habiro (topology X)).rightDerivedFunctorPlus h0
  have hi : IsIso (N.val • 𝟙 (cohomologyHabiro g hg i)) :=
    ble337_map (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i) hΓ
  exact ConcreteCategory.bijective_of_isIso (N.val • 𝟙 (cohomologyHabiro g hg i))

end Invertibility

section PowerSeriesAction
open PowerSeries
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

variable {M : Type} [AddCommGroup M] [Module Habiro M]

/-- Two additive maps commuting with the parameter agree if they agree on
a set of representatives modulo the parameter. -/
private theorem ble337_dense {R : Type} [CommRing R] (t : R)
    (hc : Function.Injective (fun a : ℕ → M => fun n => a n - H • a (n + 1)))
    (f k : R →+ M) (hf : ∀ x, f (t * x) = H • f x)
    (hk : ∀ x, k (t * x) = H • k x)
    (hd : ∀ x, ∃ y, f (x - t * y) = k (x - t * y)) : f = k := by
  choose u hu using hd
  refine AddMonoidHom.ext fun x => ?_
  let a (n : ℕ) := u^[n] x
  have e : (fun n => f (a n)) = fun n => k (a n) := by
    apply hc
    funext n
    have h1 := hu (a n)
    rw [map_sub, map_sub, hf, hk] at h1
    have h2 : a (n + 1) = u (a n) := Function.iterate_succ_apply' u n x
    rw [← h2] at h1
    exact h1
  exact congrFun e 0

/-- Agreement at one gives agreement on constant series by clearing denominators. -/
private theorem ble337_ext (N : ℕ+)
    (hc : Function.Injective (fun a : ℕ → M => fun n => a n - H • a (n + 1)))
    (hn : Function.Bijective (fun x : M => N.val • x))
    (f k : D(N) →+ M) (hf : ∀ x, f (PowerSeries.X * x) = H • f x)
    (hk : ∀ x, k (PowerSeries.X * x) = H • k x) (h1 : f 1 = k 1) : f = k := by
  refine ble337_dense PowerSeries.X hc f k hf hk fun x => ?_
  refine ⟨PowerSeries.mk fun p => coeff (p + 1) x, ?_⟩
  have hx := sub_eq_iff_eq_add'.mpr (eq_X_mul_shift_add_const x)
  rw [hx]
  obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj (N : ℤ) (constantCoeff x)
  have hd : ((N.val ^ n : ℕ) • C (constantCoeff x) : D(N)) = z • (1 : D(N)) := by
    rw [map_natCast (algebraMap ℤ B(N)), eq_intCast (algebraMap ℤ B(N)) z] at hz
    have h := congrArg (C (R := B(N))) hz
    rw [map_mul, map_pow, map_natCast, map_intCast] at h
    rw [nsmul_eq_mul, Nat.cast_pow, mul_comm, h, zsmul_eq_mul, mul_one]
  have hin : Function.Injective (fun y : M => (N.val ^ n) • y) := by
    clear hd hz
    induction n with
    | zero => simp only [pow_zero, one_smul]; exact fun _ _ h => h
    | succ n ih =>
      simp only [pow_succ, mul_smul]
      exact ih.comp hn.1
  apply hin
  dsimp only
  rw [← map_nsmul f, ← map_nsmul k, hd, map_zsmul f, map_zsmul k, h1]

private theorem ble337_base (N : ℕ+) (hn : Function.Bijective (fun x : M => N.val • x)) :
    Nonempty (Module B(N) M) := by
  let S := Submonoid.powers (N : ℤ)
  have hu : IsUnit (algebraMap ℤ (Module.End ℤ M) (N : ℤ)) := by
    rw [Module.End.isUnit_iff]
    change Function.Bijective (fun x : M => (N : ℤ) • x)
    simp only [natCast_zsmul]
    exact hn
  have hi : IsLocalizedModule S (LinearMap.id : M →ₗ[ℤ] M) := by
    refine ⟨?_, fun y => ⟨(y, 1), one_smul _ _⟩, fun {x y} he => ⟨1, congrArg (fun z : M => (1 : S) • z) he⟩⟩
    rintro ⟨_, n, rfl⟩
    change IsUnit (algebraMap ℤ (Module.End ℤ M) ((N : ℤ) ^ n))
    rw [map_pow]
    exact hu.pow n
  exact ⟨IsLocalizedModule.module S (LinearMap.id : M →ₗ[ℤ] M)⟩

/-- Evaluate a series on `c` by taking `a₀` in the unique solution of
`aₙ - h • aₙ₊₁ = coeff n x • c`. This works without assuming classical separatedness. -/
private theorem ble337_eval (N : ℕ+) [Module B(N) M]
    (hc : Function.Bijective (fun a : ℕ → M => fun n => a n - H • a (n + 1))) (c : M) :
    ∃ f : D(N) →+ M, (∀ x, f (PowerSeries.X * x) = H • f x) ∧ f 1 = c := by
  let recu : (ℕ → M) →ₗ[Habiro] (ℕ → M) := LinearMap.id - H • LinearMap.funLeft Habiro M Nat.succ
  let e := LinearEquiv.ofBijective recu hc
  let v (x : D(N)) : ℕ → M := fun n => coeff n x • c
  let a (x : D(N)) := e.symm (v x)
  let f : D(N) →+ M := AddMonoidHom.mk' (fun x => a x 0) (by
    intro x y
    have hv : v (x + y) = v x + v y := funext fun n =>
      (congrArg (· • c) (map_add (coeff n) x y)).trans (add_smul _ _ _)
    simp only [a, hv, map_add, Pi.add_apply])
  have ha (x : D(N)) (n : ℕ) : a x n - H • a x (n+1) = coeff n x • c :=
    congrFun (e.apply_symm_apply (v x)) n
  refine ⟨f, fun x => ?_, ?_⟩
  · have ht : (fun n => a (PowerSeries.X * x) (n + 1)) = a x := by
      apply hc.1
      funext n
      dsimp only
      rw [ha, ha, coeff_succ_X_mul]
    have h0 := ha (PowerSeries.X * x) 0
    rw [coeff_zero_X_mul, zero_smul, sub_eq_zero] at h0
    exact h0.trans (congrArg (H • ·) (congrFun ht 0))
  · have ht : a 1 = fun n => if n = 0 then c else 0 := by
      apply hc.1
      funext n
      dsimp only
      rw [ha, coeff_one]
      simp only [Nat.succ_ne_zero, ite_false, smul_zero, sub_zero]
      split <;> simp only [one_smul, zero_smul]
    exact congrFun ht 0

/-- Uniqueness of evaluation gives the module laws, including associativity
by comparing evaluation on `y • c` with evaluation after multiplication by `y`. -/
private theorem ble337_power (N : ℕ+)
    (hc : Function.Bijective (fun a : ℕ → M => fun n => a n - H • a (n + 1)))
    (hn : Function.Bijective (fun x : M => N.val • x)) :
    ∃! m : Module D(N) M, ∀ c, m.smul PowerSeries.X c = H • c := by
  obtain ⟨_⟩ := ble337_base N hn
  choose f hf h1 using ble337_eval (M := M) N hc
  let m : Module D(N) M := {
    smul := fun x c => f c x
    one_smul := h1
    zero_smul := fun c => map_zero (f c)
    add_smul := fun x y c => map_add (f c) x y
    smul_zero := fun x => DFunLike.congr_fun (ble337_ext N hc.1 hn (f 0) 0 (hf 0)
      (fun y => (smul_zero H).symm) (h1 0)) x
    smul_add := fun x c d => DFunLike.congr_fun (ble337_ext N hc.1 hn (f (c+d)) (f c + f d)
      (hf _) (fun y => by simp only [AddMonoidHom.add_apply, hf, smul_add])
      (by rw [AddMonoidHom.add_apply, h1, h1, h1])) x
    mul_smul := fun x y c => by
      let k := (f c).comp (AddMonoidHom.mulRight y)
      have hk (z) : k (PowerSeries.X * z) = H • k z := by
        change f c (PowerSeries.X * z * y) = H • f c (z * y)
        rw [mul_assoc, hf]
      have hk1 : k 1 = f (f c y) 1 := by
        change f c (1 * y) = _
        rw [one_mul, h1]
      exact DFunLike.congr_fun (ble337_ext N hc.1 hn k _ hk (hf _) hk1) x }
  refine ⟨m, fun c => ?_, fun m' hm' => ?_⟩
  · exact (congrArg (f c) (mul_one PowerSeries.X).symm).trans ((hf c 1).trans (congrArg (H • ·) (h1 c)))
  · let _ := m'
    refine Module.ext (funext fun x => funext fun c => ?_)
    let k := (smulAddHom D(N) M).flip c
    have hk (z) : k (PowerSeries.X * z) = H • k z := (mul_smul PowerSeries.X z c).trans (hm' _)
    exact DFunLike.congr_fun (ble337_ext N hc.1 hn k (f c) hk (hf c)
      ((one_smul D(N) c).trans (h1 c).symm)) x

private theorem ble337_h (N : ℕ+) : habiroToD N H = PowerSeries.X := by
  rw [h, map_sub, map_one, map_sub, map_one, habiroToD_q, add_sub_cancel_left]

private theorem ble337_approx (x : Habiro) : ∃ y : Habiro, ∃ z : ℤ, x - H * y = z := by
  obtain ⟨w, hw⟩ := (quotient_bijective isTaylorOrCyclotomic_h (s := 1) le_rfl).surjective
    (Ideal.Quotient.mk _ x)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [Ideal.quotientMap_mk] at hw
  have hd := Ideal.Quotient.eq.mp hw.symm
  rw [pow_one, Ideal.mem_span_singleton] at hd
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := p)
  rw [Polynomial.C_1, eq_intCast Polynomial.C] at hb
  have he := congrArg (algebraMap (Polynomial ℤ) Habiro) hb
  rw [map_sub, map_intCast, map_mul, ← h] at he
  refine ⟨a + algebraMap _ _ b, Polynomial.eval 1 p, sub_eq_iff_eq_add'.mpr ?_⟩
  rw [mul_add, add_assoc, ← he, sub_add_cancel, ← ha, sub_add_cancel]

/-- Apply the same uniqueness argument on the Habiro ring using integral
representatives modulo `h`. -/
private theorem ble337_extend (N : ℕ+)
    (hc : Function.Bijective (fun a : ℕ → M => fun n => a n - H • a (n + 1)))
    (hn : Function.Bijective (fun x : M => N.val • x)) :
    ∃! m : Module D(N) M, ∀ (x : Habiro) (c : M), m.smul (habiroToD N x) c = x • c := by
  obtain ⟨m, hm, hu⟩ := ble337_power N hc hn
  refine ⟨m, fun x c => ?_, fun m' hm' => hu m' fun c => by rw [← ble337_h N]; exact hm' H c⟩
  let _ := m
  let f := ((smulAddHom D(N) M).flip c).comp (habiroToD N).toAddMonoidHom
  let k := (smulAddHom Habiro M).flip c
  have hf (y) : f (H * y) = H • f y := by
    change habiroToD N (H * y) • c = H • (habiroToD N y • c)
    rw [map_mul, ble337_h, mul_smul]
    exact hm _
  refine DFunLike.congr_fun (ble337_dense H hc.1 f k hf (fun y => mul_smul H y c) ?_) x
  intro a
  obtain ⟨b, z, hz⟩ := ble337_approx a
  refine ⟨b, ?_⟩
  rw [hz]
  change habiroToD N z • c = (z : Habiro) • c
  rw [map_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]

private theorem ble337_complete :
    Function.Bijective (fun a : ℕ → cohomologyHabiro g hg i => fun n => a n - H • a (n + 1)) := by
  let K := DerivedCategory.Plus.ι.obj (completedSiteCohomology (smoothScheme g hg))
  have : IsIso (oneSubSmulShift K H) :=
    (completedSiteCohomology_isCompletion (smoothScheme g hg)).1
  exact (isIso_oneSubSmulShift_moduleCat_iff _ H).mp
    ((isIso_homology_map_oneSubSmulShift_iff Habiro K H i).mp inferInstance)

end PowerSeriesAction

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. "Multiplication by `N` is invertible [modulo `h`],
hence also modulo every `h^s` by induction. This gives `C` its `D`-action on passing to the derived
limit": on `Hⁱ(C)` there is exactly one structure of module over `D = B⟦h⟧` which extends the action of
`ℋ`, i.e. for which `x ∈ ℋ` acts as its image in `D`.

The uniqueness holds because `D / B[h]` is divisible by `h` whereas `Hⁱ(C)` is derived `h`-complete; the
existence because `D / B[h]` is moreover `h`-torsion-free and `N` acts invertibly on `Hⁱ(C)`. -/
theorem existsUnique_dModule :
    ∃! m : Module D(N) (cohomologyHabiro g hg i),
      ∀ (x : Habiro) (c : cohomologyHabiro g hg i), m.smul (habiroToD N x) c = x • c :=
  ble337_extend N (ble337_complete g hg i) (ble337_invert g hg i)

/-- Paper: Complete §I.3.5.3, p. 104. The group `Hⁱ(C)`, as a module over `D = B⟦h⟧`. -/
@[expose] def cohomologyD : Type := cohomologyHabiro g hg i

instance instAddCommGroupCohomologyD : AddCommGroup (cohomologyD g hg i) :=
  inferInstanceAs (AddCommGroup (cohomologyHabiro g hg i))

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. The `D`-action on `Hⁱ(C)`. -/
instance instModuleCohomologyD : Module D(N) (cohomologyD g hg i) :=
  (existsUnique_dModule g hg i).exists.choose

/-- The `D`-action on `Hⁱ(C)` extends the action of `ℋ`. -/
theorem habiroToD_smul (x : Habiro) (c : cohomologyHabiro g hg i) :
    (habiroToD N x • (show cohomologyD g hg i from c) : cohomologyD g hg i) = x • c :=
  (existsUnique_dModule g hg i).exists.choose_spec x c

end Cohomology

/-! ### Finiteness of the de Rham fibre

Apply GB Corollary 6.2.4 over the base where properness is given. The comparison with
the integral crystalline site uses the regular connection and invariance of differentials
under the étale change of base. -/

section
attribute [local instance] HasDerivedCategory.standard

-- The association for the unit crystal is private in GeneralBases.Sec6.
-- Here we use its construction at the first step of the divided power filtration.
section
open Limits Opposite Crystalline Masullo.GlobalCris
open scoped AlgebraicGeometry Pointwise
variable {H : Situation.{0}}

private def ble347_unitValue (T : Object H) :
    ((coefficients H).obj (GlobalCris.structureCrystal H)).obj (op T) ≃ₗ[(rings H).obj (op T)]
      (rings H).obj (op T) :=
  ((PresheafOfModules.evaluation (rings H) (op T)).mapIso (eqToIso (coefficients_structureCrystal H))).toLinearEquiv

private theorem ble347_unitValue_map {T T' : Object H} (f : T ⟶ T')
    (m : ((coefficients H).obj (GlobalCris.structureCrystal H)).obj (op T')) :
    ble347_unitValue T (((coefficients H).obj (GlobalCris.structureCrystal H)).map f.op m) =
      f.ring (ble347_unitValue T' m) :=
  PresheafOfModules.naturality_apply (eqToHom (coefficients_structureCrystal H)) f.op m

private def ble347_unitAtChart (c : Chart H) [Algebra.FiniteType c.A c.base.R] (T : Cris c.base) :
    (fixedCrystal (GlobalCris.structureCrystal H) c).value T ≃ₗ[T.B] T.B := ble347_unitValue (Object.mk c T)

/-- The two first-order restrictions of the unit coincide. The Leibniz
rule then computes the crystalline connection on every scalar multiple. -/
private theorem ble347_unitConnection (c : Chart H) [Algebra.FiniteType c.A c.base.R] (T : Cris c.base)
    (m : (fixedCrystal (GlobalCris.structureCrystal H) c).value T) :
    let v := ble347_unitAtChart c T
    let F := fixedCrystal (GlobalCris.structureCrystal H) c
    F.connection T m = v.symm 1 ⊗ₜ[T.B] T.d (v m) := by
  intro v F
  let one := v.symm 1
  have key : F.connection T one = 0 := by
    obtain ⟨p, _, h⟩ := T.firstOrder_sections
    obtain ⟨l, hl, _⟩ := h .left
    obtain ⟨r, hr, _⟩ := h .right
    obtain ⟨ι, hi, _, hc⟩ := (F.existsUnique_connection T).exists.choose_spec l r hl hr
    apply hi
    rw [map_zero]
    apply (hc one).trans
    apply sub_eq_zero.mpr
    apply (ble347_unitValue (Object.mk c T.firstOrder)).injective
    have lval := ble347_unitValue_map (c.fixed.map l.op) one
    have rval := ble347_unitValue_map (c.fixed.map r.op) one
    have eqOne : l.hom (v (v.symm 1)) = r.hom (v (v.symm 1)) := by
      rw [v.apply_symm_apply]
      exact l.hom.map_one.trans r.hom.map_one.symm
    exact lval.trans (eqOne.trans rval.symm)
  have hm : v m • one = m := by
    apply v.injective
    rw [v.map_smul, v.apply_symm_apply, smul_eq_mul, mul_one]
  calc
    _ = F.connection T (v m • one) := congrArg _ hm.symm
    _ = one ⊗ₜ[T.B] T.d (v m) := by rw [(F.connection T).leibniz, key, smul_zero, zero_add]

section
private theorem ble347_fiberOneIdeal {A : DividedPowerRing.{0}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (P : CrystalPresentation S) :
    (P.fiber 0).B.ideal = ⊥ := by
  let I := P.envelope.object.ideal
  have h : P.filtration.level 1 = I := by
    change ((1 : ℕ).factorial : P.envelope.object) • P.envelope.object.dividedPowers.pdFiltration 1 = I
    rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]
  change I.map (Ideal.Quotient.mk (P.filtration.level 1)) = ⊥
  rw [Ideal.map_eq_bot_iff_le_ker, h]
  exact fun _ hmem ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hmem

private def ble347_regularValue [Smooth H.f] (c : EmbeddedChart (selfEmbedding H)) :
    ((coefficients H).obj (GlobalCris.structureCrystal H)).obj (op (c.level 0)) ≃+ Γ(H.X, c.U.1) :=
  (ble347_unitValue (c.level 0)).toAddEquiv.trans
    (AlgEquiv.ofBijective (c.P.fiber 0).augmentation
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ((c.P.fiber 0).ker_eq.trans (ble347_fiberOneIdeal c.P)),
        (c.P.fiber 0).surjective⟩).toAddEquiv

private theorem ble347_regularFormMap {A : DividedPowerRing.{0}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (P : CrystalPresentation S) :
    ∃ g : (P.fiber 0).Omega →+ KaehlerDifferential A S.R,
      (∀ b, g ((P.fiber 0).d b) = KaehlerDifferential.D A S.R ((P.fiber 0).augmentation b)) ∧
      ∀ b x, g (b • x) = (P.fiber 0).augmentation b • g x := by
  let T := P.fiber 0
  let Ω := KaehlerDifferential A S.R
  let : Module T.B Ω := Module.compHom Ω T.augmentation.toRingHom
  let d : DividedPowerDerivation A T.B (algebraMap A T.B) Ω := {
    toFun := fun b ↦ KaehlerDifferential.D A S.R (T.augmentation b)
    map_add' := fun x y ↦ by rw [map_add, map_add]
    map_smul' := fun n x ↦ by rw [map_zsmul, map_zsmul]; rfl
    map_one_eq_zero' := by
      change KaehlerDifferential.D A S.R (T.augmentation 1) = 0
      rw [map_one, Derivation.map_one_eq_zero]
    leibniz' := fun x y ↦ by
      change KaehlerDifferential.D A S.R (T.augmentation (x*y)) = _
      rw [map_mul, Derivation.leibniz]; rfl
    map_ringHom' := fun a ↦ by
      change KaehlerDifferential.D A S.R (T.augmentation (algebraMap A T.B a)) = 0
      rw [T.augmentation.commutes, Derivation.map_algebraMap]
    map_dpow' := fun n hn x hx ↦ by
      have hx0 : x = 0 := Ideal.mem_bot.mp (ble347_fiberOneIdeal P ▸ hx)
      rw [hx0, T.B.dividedPowers.dpow_eval_zero hn.ne']
      change KaehlerDifferential.D A S.R (T.augmentation 0) = _ • KaehlerDifferential.D A S.R (T.augmentation 0)
      rw [map_zero, map_zero, smul_zero] }
  obtain ⟨g, hg, _⟩ := T.d_universal d
  exact ⟨g.toAddMonoidHom, hg, fun b x ↦ g.map_smul b x⟩
end
section

/-- Augmentation at precision one identifies the structure crystal and its
connection with the structure sheaf and the ordinary differential. -/
private theorem ble347_regularAssociation [Smooth H.f]
    (conn : ZariskiConnection (H := H) (SheafOfModules.unit H.X.ringCatSheaf))
    (hd : ∀ (c : Chart H) (m : c.base.R), conn.nabla c m =
      (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R m) :
    Nonempty (Association (GlobalCris.structureCrystal H) (SheafOfModules.unit H.X.ringCatSheaf) conn) := by
  let F := GlobalCris.structureCrystal H
  let M := SheafOfModules.unit H.X.ringCatSheaf
  refine ⟨{ value := ble347_regularValue, laws := ⟨?_, ?_, ?_⟩ }⟩
  · intro c b m
    let T := c.P.fiber 0
    let v := ble347_unitAtChart c.toChart T
    let n : (fixedCrystal F c.toChart).value T := m
    exact (congrArg T.augmentation (v.map_smul b n)).trans (map_mul T.augmentation b (v n))
  · intro c c' f m
    exact (congrArg (c.P.fiber 0).augmentation (ble347_unitValue_map f m)).trans (f.aug_comm _)
  · intro c
    let T := c.P.fiber 0
    let v := ble347_unitAtChart c.toChart T
    let M' := (fixedCrystal F c.toChart).value T
    obtain ⟨g, hgd, hgs⟩ := ble347_regularFormMap c.P
    let incl : KaehlerDifferential c.A c.base.R →+ c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R :=
      (TensorProduct.mk c.base.R (c.sections M) _ (1 : c.base.R)).toAddMonoidHom
    let e := incl.comp (g.comp ((TensorProduct.lid T.B T.Omega).toLinearMap.comp
      (v.toLinearMap.rTensor T.Omega)).toAddMonoidHom)
    have hgen (m : M') (b : T.B) : e (m ⊗ₜ[T.B] T.d b) =
        (show c.sections M from ble347_regularValue c m) ⊗ₜ[c.base.R]
          KaehlerDifferential.D c.A c.base.R (T.augmentation b) := by
      change incl (g ((TensorProduct.lid T.B T.Omega) ((v.toLinearMap.rTensor T.Omega) (m ⊗ₜ[T.B] T.d b)))) = _
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hgs, hgd]
      change (1 : c.base.R) ⊗ₜ[c.base.R] (T.augmentation (v m) • _) = (T.augmentation (v m)) ⊗ₜ[c.base.R] _
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    refine ⟨e, hgen, fun m ↦ ?_⟩
    refine Eq.trans ?_ (hd c.toChart (ble347_regularValue c m)).symm
    rw [ble347_unitConnection c.toChart T m, hgen]
    have hone : ble347_regularValue c (v.symm 1) = (1 : c.base.R) := by
      change T.augmentation (v (v.symm 1)) = 1
      rw [v.apply_symm_apply, map_one]
    exact congrArg (fun t : c.base.R ↦ t ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R (T.augmentation (v m))) hone
end

/-- The transitivity sequence has zero left term since the base is étale over ℤ. -/
private def ble347_diff (A R : Type) [CommRing A] [CommRing R] [Algebra A R]
    [Algebra.Etale ℤ A] : KaehlerDifferential ℤ R ≃ₗ[R] KaehlerDifferential A R :=
  LinearEquiv.ofBijective (KaehlerDifferential.map ℤ A R R)
    ⟨LinearMap.ker_eq_bot.mp (by
      rw [← KaehlerDifferential.range_mapBaseChange]
      exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)),
      KaehlerDifferential.map_surjective ℤ A R⟩

private def ble347_equiv {A A' R : Type} [CommRing A] [CommRing A'] [CommRing R]
    [Algebra A R] [Algebra A' R] [Algebra.Etale ℤ A] [Algebra.Etale ℤ A'] :
    KaehlerDifferential A R ≃ₗ[R] KaehlerDifferential A' R :=
  (ble347_diff A R).symm.trans (ble347_diff A' R)

private theorem ble347_equiv_D {A A' R : Type} [CommRing A] [CommRing A'] [CommRing R]
    [Algebra A R] [Algebra A' R] [Algebra.Etale ℤ A] [Algebra.Etale ℤ A'] (r : R) :
    ble347_equiv (A' := A') (KaehlerDifferential.D A R r) = KaehlerDifferential.D A' R r := by
  have hd (B : Type) [CommRing B] [Algebra B R] [Algebra.Etale ℤ B] :
      ble347_diff B R (KaehlerDifferential.D ℤ R r) = KaehlerDifferential.D B R r :=
    KaehlerDifferential.map_D ℤ B R R r
  rw [← hd A, ble347_equiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hd]

private def ble347_wedge {R M P : Type} [CommRing R] [AddCommGroup M] [AddCommGroup P]
    [Module R M] [Module R P] (k : ℕ) (e : M ≃ₗ[R] P) :
    (⋀[R]^k M) ≃ₗ[R] (⋀[R]^k P) :=
  LinearEquiv.ofBijective (exteriorPower.map k e.toLinearMap)
    ⟨exteriorPower.map_injective e.symm.toLinearMap e.symm_comp,
      exteriorPower.map_surjective e.surjective⟩

private theorem ble347_etale {S : Scheme.{0}} (h : Etale (specZIsTerminal.from S))
    (V : S.affineOpens) : Algebra.Etale ℤ Γ(S, V.1) := by
  have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  have h' : Etale (V.2.fromSpec ≫ specZIsTerminal.from S) := inferInstance
  rw [specZIsTerminal.hom_ext (V.2.fromSpec ≫ specZIsTerminal.from S)
    (Spec.map (CommRingCat.ofHom (algebraMap ℤ Γ(S, V.1)))),
    HasRingHomProperty.Spec_iff (P := @Etale)] at h'
  exact RingHom.etale_algebraMap.mp h'
end

section
open Limits Opposite Masullo.GlobalCris Masullo.Complete.UncompletedCrystalline
open scoped AlgebraicGeometry
variable (H : Situation.{0}) [IsAffine H.S.scheme]
local notation "Z" => integralSituation H.X
local notation "OU" => SheafOfModules.unit H.X.ringCatSheaf

/-- Keep the same open in the source and use the whole affine base. -/
private def ble347_chart (c : Chart Z) : Chart H :=
  ⟨⟨⊤, isAffineOpen_top _⟩, c.U, fun _ _ => trivial⟩

private theorem ble347_zEtale : Etale (specZIsTerminal.from (Spec (CommRingCat.of ℤ))) := by
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from (Spec (CommRingCat.of ℤ)))
    (𝟙 (Spec (CommRingCat.of ℤ)))]
  infer_instance

private def ble347_one (he : Etale (specZIsTerminal.from H.S.scheme)) (c : Chart Z) :
    letI : Algebra (ble347_chart H c).A c.base.R := (ble347_chart H c).base.alg
    KaehlerDifferential (ble347_chart H c).A c.base.R ≃ₗ[c.base.R] KaehlerDifferential c.A c.base.R :=
  letI : Algebra (ble347_chart H c).A c.base.R := (ble347_chart H c).base.alg
  haveI : Algebra.Etale ℤ (ble347_chart H c).A := ble347_etale he (ble347_chart H c).V
  haveI : Algebra.Etale ℤ c.A := ble347_etale ble347_zEtale c.V
  ble347_equiv

private theorem ble347_D (he : Etale (specZIsTerminal.from H.S.scheme)) (c : Chart Z) (x : c.base.R) :
    ble347_one H he c (KaehlerDifferential.D (ble347_chart H c).A (ble347_chart H c).base.R x) =
      KaehlerDifferential.D c.A c.base.R x := by
  let : Algebra (ble347_chart H c).A c.base.R := (ble347_chart H c).base.alg
  have : Algebra.Etale ℤ (ble347_chart H c).A := ble347_etale he (ble347_chart H c).V
  have : Algebra.Etale ℤ c.A := ble347_etale ble347_zEtale c.V
  exact ble347_equiv_D (A := (ble347_chart H c).A) (A' := c.A) x

private def ble347_many (he : Etale (specZIsTerminal.from H.S.scheme)) (c : Chart Z) (k : ℕ) :
    (ble347_chart H c).forms OU k ≃+ c.forms OU k :=
  letI : Algebra (ble347_chart H c).A c.base.R := (ble347_chart H c).base.alg
  ((ble347_wedge k (ble347_one H he c)).lTensor (c.sections OU)).toAddEquiv

private theorem ble347_mono (he : Etale (specZIsTerminal.from H.S.scheme)) (c : Chart Z)
    (k : ℕ) (m : c.sections OU) (t : Fin k → c.base.R) :
    ble347_many H he c k ((ble347_chart H c).monomial OU m t) = c.monomial OU m t := by
  let : Algebra (ble347_chart H c).A c.base.R := (ble347_chart H c).base.alg
  let e := ble347_one H he c
  refine Eq.trans (TensorProduct.congr_tmul (LinearEquiv.refl c.base.R (c.sections OU))
    (ble347_wedge k e) m (exteriorPower.ιMulti c.base.R k
      (fun j => KaehlerDifferential.D (ble347_chart H c).A c.base.R (t j)))) ?_
  refine congrArg (fun w : ⋀[c.base.R]^k (KaehlerDifferential c.A c.base.R) => m ⊗ₜ[c.base.R] w) ?_
  refine (exteriorPower.map_apply_ιMulti (n := k) e.toLinearMap
    (fun j => KaehlerDifferential.D (ble347_chart H c).A c.base.R (t j))).trans ?_
  exact congrArg (exteriorPower.ιMulti c.base.R k) (funext fun i => ble347_D H he c (t i))

/-- The same sheaf complex computes both de Rham complexes. On monomials the
change of coefficients carries restrictions and the two regular connections to each other. -/
private theorem ble347_twist (he : Etale (specZIsTerminal.from H.S.scheme))
    {a : ZariskiConnection (H := H) OU} {b : ZariskiConnection (H := Z) OU}
    (ha : ∀ (c : Chart H) (m : c.base.R),
      a.nabla c m = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R m)
    (hb : ∀ (c : Chart Z) (m : c.base.R),
      b.nabla c m = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R m)
    (K : TwistedDeRham a) : ∃ L : TwistedDeRham b, L.complex = K.complex := by
  let T : TwistedDeRham.Data (H := Z) OU := ⟨K.complex,
    fun c k => (K.sections (ble347_chart H c) k).trans (ble347_many H he c k)⟩
  have hm (c : Chart Z) (k : ℕ) (m : c.sections OU) (t : Fin k → c.base.R) :
      (T.sections c k).symm (c.monomial OU m t) =
      (K.sections (ble347_chart H c) k).symm ((ble347_chart H c).monomial OU m t) :=
    congrArg (K.sections (ble347_chart H c) k).symm
      ((ble347_many H he c k).symm_apply_eq.mpr (ble347_mono H he c k m t).symm)
  refine ⟨⟨T, ⟨?_, ?_⟩⟩, rfl⟩
  · intro c d h _ k m t
    rw [hm]
    exact (congrArg (ble347_many H he c k)
      (K.laws.restrict (a := ble347_chart H c) (b := ble347_chart H d) h le_rfl k m t)).trans
        (ble347_mono H he c k _ _)
  · intro c k t
    let d := ble347_chart H c
    let : Algebra d.A c.base.R := d.base.alg
    obtain ⟨w, hw, hw'⟩ := K.laws.differential d k t
    let v := ((ble347_one H he c).lTensor (c.sections OU)).toAddEquiv
    let f := (ble347_many H he c (k+1)).toAddMonoidHom.comp (w.comp v.symm.toAddMonoidHom)
    have hf (m : c.sections OU) (x : c.base.R) :
        f (m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R x) =
          c.monomial OU m (Fin.cons x t) := by
      have h : v.symm (m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R x) =
          m ⊗ₜ[c.base.R] KaehlerDifferential.D d.A c.base.R x :=
        v.symm_apply_eq.mpr (congrArg (fun z => m ⊗ₜ[c.base.R] z) (ble347_D H he c x).symm)
      exact (congrArg (fun z => ble347_many H he c (k+1) (w z)) h).trans
        ((congrArg (ble347_many H he c (k+1)) (hw m x)).trans (ble347_mono H he c _ _ _))
    refine ⟨f, hf, fun m => ?_⟩
    rw [hm, hb c m]
    refine Eq.trans ?_ (hf (1 : c.base.R) m).symm
    have h := (hw' m).trans ((congrArg w (ha d m)).trans (hw (1 : d.base.R) m))
    exact (congrArg (ble347_many H he c (k+1)) h).trans
      (ble347_mono H he c (k+1) (1 : c.base.R) (Fin.cons m t))

end

section
open Limits Opposite Masullo.GlobalCris Masullo.Complete.UncompletedCrystalline
open scoped AlgebraicGeometry

/-- Use the common de Rham complex to transport finiteness to integral crystalline cohomology.
Only the morphism to the affine base has to be proper. -/
private theorem ble347_compare (H : Situation.{0}) [IsAffine H.S.scheme] [Smooth H.f]
    [IsProper H.f] [IsNoetherianRing Γ(H.S.scheme, ⊤)]
    (he : Etale (specZIsTerminal.from H.S.scheme))
    (hz : Smooth (integralSituation H.X).f) (j : ℤ) :
    ∃ _ : Module Γ(H.S.scheme, ⊤) ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} j).obj
      ((crystallineSections (integralSituation H.X)).obj
        (GlobalCris.structureCrystal (integralSituation H.X)))),
      Module.Finite Γ(H.S.scheme, ⊤) ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} j).obj
        ((crystallineSections (integralSituation H.X)).obj
          (GlobalCris.structureCrystal (integralSituation H.X)))) := by
  let M := SheafOfModules.unit H.X.ringCatSheaf
  have hM : M.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit
  obtain ⟨a, hi, hq, ha⟩ := regularConnection_exists H
  obtain ⟨K⟩ := twistedDeRham_exists (H := H) M hM a hi
  obtain ⟨F, ⟨e⟩⟩ := associatedCrystal_exists (H := H) M hM a hq hi
  obtain ⟨b, hi', hq', hb⟩ := regularConnection_exists (integralSituation H.X)
  obtain ⟨e'⟩ := ble347_regularAssociation b hb
  obtain ⟨L, hl⟩ := ble347_twist H he (a := a) (b := b) ha hb K
  obtain ⟨u⟩ := globalaffbase (H := H) M hM a hq hi F e K
  obtain ⟨v⟩ := globalaffbase (H := integralSituation H.X) M hM b hq' hi' _ e' L
  obtain ⟨act, -, hf⟩ := globalaffbase_finite (H := H) M hM
    (fun U => inferInstanceAs (Module.Finite Γ(H.X, U.1) Γ(H.X, U.1))) a hq hi F e j
  let i := (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} j).mapIso
    (v ≪≫ (zariskiSections H.X).mapIso (eqToIso hl) ≪≫ u.symm)
  let l := i.addCommGroupIsoToAddEquiv
  let : Module Γ(H.S.scheme, ⊤) ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} j).obj
      ((crystallineSections H).obj F)) := act
  have : Module.Finite Γ(H.S.scheme, ⊤) ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} j).obj
      ((crystallineSections H).obj F)) := hf
  let m := l.module Γ(H.S.scheme, ⊤)
  exact ⟨m, Module.Finite.equiv (l.linearEquiv Γ(H.S.scheme, ⊤)).symm⟩
end

section
open Masullo.GlobalCris Masullo.Complete.UncompletedCrystalline
open StacksDraft.DerivedCategoryHomology

private theorem ble347_transport {A B : Type} [CommRing A] [CommRing B]
    {M : Type} {P : Type 1} [AddCommGroup M] [AddCommGroup P]
    (r : A ≃+* B) (e : M ≃+ P) [Module A P] [Module.Finite A P] :
    ∃ _ : Module B M, Module.Finite B M := by
  let : Module B P := Module.compHom P r.symm.toRingHom
  let f : P →ₛₗ[r.toRingHom] P :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => congrArg (fun a : A => a • x) (r.symm_apply_apply a).symm }
  have : Module.Finite B P := Module.Finite.of_surjective f Function.surjective_id
  let m := e.module B
  exact ⟨m, Module.Finite.equiv (e.linearEquiv B).symm⟩

private theorem ble347_forget (Y : Scheme.{0}) (K : DerivedCategory (ModuleCat.{0} ℤ)) (i : ℤ)
    (e : lift.obj K ≅ DerivedCategory.Plus.ι.obj (crystallineModules Y)) :
    Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj K) ≃+
      ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} i).obj
        ((crystallineSections (integralSituation Y)).obj
          (GlobalCris.structureCrystal (integralSituation Y))))) := by
  let U := forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}
  obtain ⟨v⟩ := crystallineModules_forget Y
  let u := (mapDerivedCategoryHomologyIso liftModules i).symm.app K ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{1} ℤ) i).mapIso e
  let l := U.mapIso u ≪≫
    (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso U i).symm.app (crystallineModules Y) ≪≫
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} i).mapIso v
  exact ⟨AddEquiv.ulift.symm.trans l.addCommGroupIsoToAddEquiv⟩

private def ble347_situation {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N))) :
    Situation.{0} where
  S := Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of B(N)))
  X := Y
  f := g
  extends_pd _ _ _ := extends_of_eq_bot _ (SheafOfModules.Submodule.bot_obj _ _) _

private theorem ble347_forms {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (hg : Smooth g) (hp : IsProper g) (i : ℤ)
    (K : DerivedCategory (ModuleCat.{0} ℤ))
    (e : lift.obj K ≅ DerivedCategory.Plus.ι.obj (crystallineModules Y)) :
    ∃ _ : Module B(N) ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj K),
      Module.Finite B(N) ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj K) := by
  let H := ble347_situation g
  let r : Γ(H.S.scheme, ⊤) ≃+* B(N) := (Scheme.ΓSpecIso (CommRingCat.of B(N))).commRingCatIsoToRingEquiv
  have : IsAffine H.S.scheme := inferInstanceAs (IsAffine (Spec (CommRingCat.of B(N))))
  have : Smooth H.f := hg
  have : IsProper H.f := hp
  have : IsNoetherianRing Γ(H.S.scheme, ⊤) := isNoetherianRing_of_ringEquiv B(N) r.symm
  have he : Etale (specZIsTerminal.from (Spec (CommRingCat.of B(N)))) := by
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from (Spec (CommRingCat.of B(N))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ B(N))))]
    infer_instance
  obtain ⟨u⟩ := ble347_forget Y K i e
  obtain ⟨act, hf⟩ := ble347_compare H he (smoothSchemes_of_smooth g hg) i
  exact @ble347_transport _ _ _ _ _ _ _ _ r u act hf
end
end

/-! ### Lifting generators through the derived completion -/

section
open Masullo.ADII Masullo.ADII.Hab
open Masullo.Complete.CrystallineSite Masullo.Complete.UncompletedCrystalline
open Masullo.Complete.Globalisation Masullo.ADII.Scholze.Projectivity
open StacksDraft.DerivedCategoryHomology
attribute [local instance] HasDerivedCategory.standard
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

section
open PowerSeries

/-- Iterating the generation relation modulo X produces formal power series coefficients.
Uniqueness of solutions of the completion recurrence gives the equality in the module. -/
private theorem ble347_lift {R M : Type} [CommRing R] [AddCommGroup M] [Module R⟦X⟧ M]
    (hc : Function.Injective (fun a : ℕ → M => fun n => a n - (X : R⟦X⟧) • a (n+1)))
    {d : ℕ} (v : Fin d → M)
    (hd : ∀ x : M, ∃ (b : Fin d → R) (y : M), x - (X : R⟦X⟧) • y = ∑ j, C (b j) • v j) :
    Module.Finite R⟦X⟧ M := by
  choose b y hy using hd
  apply Module.finite_def.mpr
  refine Submodule.fg_iff_exists_fin_generating_family.mpr ⟨d, v, Submodule.eq_top_iff'.mpr ?_⟩
  intro x
  let a (n : ℕ) := y^[n] x
  let c (n : ℕ) (j : Fin d) := PowerSeries.mk fun k => b (a (n+k)) j
  have hcoeff (n : ℕ) (j : Fin d) : c n j - PowerSeries.X * c (n+1) j = C (b (a n) j) := by
    ext k
    cases k with
    | zero => simp only [c, map_sub, coeff_zero_X_mul, sub_zero, coeff_mk, Nat.add_zero, coeff_zero_C]
    | succ k =>
      simp only [c, map_sub, coeff_succ_X_mul, coeff_mk, Nat.succ_add, Nat.add_succ,
        sub_self, coeff_succ_C]
  have he : a = fun n => ∑ j, c n j • v j := by
    apply hc
    funext n
    dsimp only
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp only [← mul_smul, ← sub_smul, hcoeff]
    dsimp only [a]
    rw [Function.iterate_succ_apply']
    exact hy _
  exact (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨c 0, (congrFun he 0).symm⟩

/-- An additive map between ℤ[1/N]-modules is automatically linear. Lift a finite generating
family of its image when its kernel is contained in X times the source. -/
private theorem ble347_finite (N : ℕ+) {M P : Type} [AddCommGroup M] [Module D(N) M]
    [AddCommGroup P] [Module B(N) P] [Module.Finite B(N) P]
    (hc : Function.Injective (fun a : ℕ → M => fun n => a n - (X : D(N)) • a (n+1)))
    (f : M →+ P) (hk : ∀ x, f x = 0 → ∃ y, (X : D(N)) • y = x) :
    Module.Finite D(N) M := by
  let : Module B(N) M := Module.compHom M (C (R := B(N)))
  let q : M →ₗ[B(N)] P := {
    __ := f
    map_smul' := by
      intro r x
      obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj (N : ℤ) r
      let a := algebraMap ℤ B(N) (N : ℤ) ^ n
      have hu : IsUnit a := (IsLocalization.Away.algebraMap_isUnit (S := B(N)) (N : ℤ)).pow n
      have ha (y : M) : f (a • y) = a • f y := by
        dsimp only [a]
        rw [← map_pow, eq_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
      have hz' : r * a = algebraMap ℤ B(N) z := hz
      refine hu.smul_left_cancel.mp ?_
      change a • f (r • x) = a • (r • f x)
      rw [← ha, ← mul_smul, ← mul_smul, mul_comm a r, hz', eq_intCast,
        Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul] }
  obtain ⟨d, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (LinearMap.range q))
  choose v hv using fun j => (LinearMap.mem_range.mp (hw ▸
    (Submodule.subset_span (Set.mem_range_self (f := w) j) : w j ∈ Submodule.span B(N) (Set.range w)) :
    w j ∈ LinearMap.range q))
  refine ble347_lift hc v fun x => ?_
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun B(N)).mp
    (hw.symm ▸ (LinearMap.mem_range_self q x) : q x ∈ Submodule.span B(N) (Set.range w))
  have hz : q (x - ∑ j, b j • v j) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_smul, hv, hb]
  obtain ⟨y, hy⟩ := hk (x - ∑ j, b j • v j) hz
  exact ⟨b, y, by rw [hy, sub_sub_cancel]; rfl⟩
end

section
variable {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ)

private theorem ble347_h_action (x : cohomologyD g hg i) :
    (PowerSeries.X : D(N)) • x = (let y : cohomologyHabiro g hg i := x; H • y) := by
  have hx := habiroToD_smul g hg i H x
  have ht : habiroToD N H = PowerSeries.X := by
    rw [h, map_sub, map_one, map_sub, map_one, habiroToD_q, add_sub_cancel_left]
  rw [ht] at hx
  exact hx

private theorem ble347_special (K : DerivedCategory (ModuleCat.{0} Habiro)) :
    Nonempty (precision H K i 0 ≅ (ModuleCat.restrictScalars TaylorNerve.aug).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj (fibreAtOne.obj K))) := by
  let F := ModuleCat.restrictScalars.{0} TaylorNerve.aug
  obtain ⟨e⟩ := fibreAtOne_cone
  rw [precision, PrincipalTorsionTower.principalDerivedTensorSystem_obj, pow_one]
  exact ⟨(DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) i).mapIso
    ((e.app (DerivedCategory.Q.objPreimage K)).symm ≪≫
      F.mapDerivedCategory.mapIso (fibreAtOne.mapIso (DerivedCategory.Q.objObjPreimageIso K))) ≪≫
    (mapDerivedCategoryHomologyIso F i).app _⟩

/-- The exact sequence for the fibre gives a map to de Rham cohomology with kernel hHⁱ.
Derived completeness supplies injectivity of the recurrence used to lift generators. -/
private theorem ble347_finite_of_forms
    (R : IntegralModel (zariski (smoothScheme g hg)) (zariskiForms (smoothScheme g hg)))
    (hR : ∃ _ : Module B(N) ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj R.sections),
      Module.Finite B(N) ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj R.sections)) :
    Module.Finite D(N) (cohomologyD g hg i) := by
  let Z := smoothScheme g hg
  let K := DerivedCategory.Plus.ι.obj (completedSiteCohomology Z)
  obtain ⟨T⟩ := exists_threeValues Z
  obtain ⟨a⟩ := cohomology_iso_affineRule Z T.site
  obtain ⟨b, -⟩ := etale_deRham T.et R
  have hc := completedSiteCohomology_isCompletion Z
  let e := (@asIso _ _ _ _ _ (isIso_fibreAtOne_map _ hc.2)).symm ≪≫
    fibreAtOne.mapIso a ≪≫ fibreSiteEtale T ≪≫ b
  obtain ⟨p⟩ := ble347_special i K
  let u := p ≪≫ (ModuleCat.restrictScalars TaylorNerve.aug).mapIso
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).mapIso e)
  obtain ⟨m, hm⟩ := hR
  refine ble347_finite N (P := ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj R.sections))
    ?_ (toPrecision H K i 0 ≫ u.hom).hom.toAddMonoidHom ?_
  · intro a b hab
    apply recurrence_injective H K hc.1 i
    funext n
    have hn := congrFun hab n
    dsimp only at hn
    rw [ble347_h_action, ble347_h_action] at hn
    exact hn
  · intro x hx
    have hz : toPrecision H K i 0 x = 0 :=
      u.toLinearEquiv.injective (hx.trans (map_zero u.hom.hom).symm)
    obtain ⟨y, hy⟩ := (toPrecision_eq_zero_iff H K i 0 x).mp hz
    rw [pow_one] at hy
    exact ⟨y, (ble347_h_action g hg i y).trans hy⟩
end
end

section Cohomology

open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite
open Masullo.ADI.Scholze (shToBettiD shToBettiD_spec bettiCoh)

attribute [local instance] HasDerivedCategory.standard

variable {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ)

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. For `Y` smooth and proper over `B` the complex
`C` is perfect over `D`, so each `Hⁱ(C)` is a finite module over the noetherian ring `D`. -/
theorem finite_cohomologyD (hp : IsProper g) : Module.Finite D(N) (cohomologyD g hg i) := by
  let Z := smoothScheme g hg
  obtain ⟨R⟩ := UncompletedCrystalline.exists_zariskiForms_model Z
  obtain ⟨T⟩ := Globalisation.exists_threeValues Z
  obtain ⟨e⟩ := (UncompletedCrystalline.crystallineComparison_values T R).2.2
  exact ble347_finite_of_forms g hg i R (ble347_forms g hg hp i R.sections e)

/-! ### The modules `Q_Y`, `V_Y`, `Q^f`, `E` -/

/-- Paper: Complete Theorem I.3.5.3.2 and §I.3.5.3, pp. 103–104. The `L`-module
`Q_Y = Hⁱ(C)[1/h]`, `L = D[1/h]`. -/
@[expose] def QY : Type := L(N) ⊗[D(N)] cohomologyD g hg i

instance instAddCommGroupQY : AddCommGroup (QY g hg i) :=
  inferInstanceAs (AddCommGroup (L(N) ⊗[D(N)] cohomologyD g hg i))

instance instModuleQY : Module L(N) (QY g hg i) :=
  inferInstanceAs (Module L(N) (L(N) ⊗[D(N)] cohomologyD g hg i))

instance instModuleDQY : Module D(N) (QY g hg i) :=
  inferInstanceAs (Module D(N) (L(N) ⊗[D(N)] cohomologyD g hg i))

instance instIsScalarTowerQY : IsScalarTower D(N) L(N) (QY g hg i) :=
  inferInstanceAs (IsScalarTower D(N) L(N) (L(N) ⊗[D(N)] cohomologyD g hg i))

/-- The map `Hⁱ(C) → Q_Y = Hⁱ(C)[1/h]`. -/
@[expose] def toQY : cohomologyD g hg i →ₗ[D(N)] QY g hg i :=
  TensorProduct.mk D(N) L(N) (cohomologyD g hg i) 1

/-- For every module `H` over `D`, the map `H → L ⊗_D H` is the localization at the powers of `h`. -/
private theorem sw327_41_isLocalizedModule_mk (N : ℕ+) (H : Type) [AddCommGroup H] [Module D(N) H] :
    IsLocalizedModule (Submonoid.powers (PowerSeries.X : D(N))) (TensorProduct.mk D(N) L(N) H 1) :=
  (isLocalizedModule_iff_isBaseChange (Submonoid.powers (PowerSeries.X : D(N))) L(N) _).mpr
    (TensorProduct.isBaseChange D(N) H L(N))

/-- Paper: Complete §I.3.5.3, p. 104. "`Q_Y = Hⁱ(C)[1/h]`": the map `Hⁱ(C) → Q_Y` is the
localization at the powers of `h`. -/
theorem isLocalizedModule_toQY :
    IsLocalizedModule (Submonoid.powers (PowerSeries.X : D(N))) (toQY g hg i) :=
  sw327_41_isLocalizedModule_mk N (cohomologyD g hg i)

/-- Paper: Complete Theorem I.3.5.3.2 and §I.3.5.3, pp. 103–104. The `L`-module
`V_Y = Hⁱ(Y(ℂ), ℤ) ⊗_ℤ L`, with `Hⁱ(Y(ℂ), ℤ)` the integral singular cohomology of the space of complex
points. -/
@[expose] def VY : Type := L(N) ⊗[ℤ] bettiCoh g i

instance instAddCommGroupVY : AddCommGroup (VY g i) :=
  inferInstanceAs (AddCommGroup (L(N) ⊗[ℤ] bettiCoh g i))

instance instModuleVY : Module L(N) (VY g i) :=
  inferInstanceAs (Module L(N) (L(N) ⊗[ℤ] bettiCoh g i))

end Cohomology

end Masullo.Complete.BettiLattices
